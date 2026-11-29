"""Reconstruct the frozen inputs and reconcile the five completed Lean runs."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
AUDIT = HERE.parent / "native-runtime-audit"
BUNDLE = HERE.parents[1] / "formalization-19835"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    stop = HERE / "stopped-direct-report.json"
    require(digest(stop) == "cbfb2e5c48ee2ecc567ebc0c5b05730e153cbda4c346a9807528aad7310a8d5a",
            "the historical stop report differs")
    report = read(stop)
    require(report["optional_second_evaluation_complete"] is False, "unexpected run status")
    sums = AUDIT / "SHA256SUMS"
    require(digest(sums) == report["published_public_ir_manifest_sha256"], "frozen IR manifest differs")
    pins = dict(line.split("  ", 1)[::-1] for line in sums.read_text(encoding="ascii").splitlines())
    for name in ("direct/direct.py", "evidence/concrete-goals.json"):
        require(digest(AUDIT / name) == pins[name], f"frozen audit input differs: {name}")
    goals = read(AUDIT / "evidence/concrete-goals.json")["by_piece"]
    require(len(goals) == report["actual_frozen_native_goal_fields_previously_matched"] == 902,
            "unexpected number of compiled goals")
    inventory = read(HERE / "scheduled-inputs.json")
    require(digest(HERE / "scheduled-inputs.json") ==
            "6942da7f06249ba00728be98aa696958d65a386bb227a855bafa8ac320b01286",
            "the historical scheduling inventory differs")
    provenance = {item["chunk"]: item for item in read(HERE / "receipt-provenance.json")}
    details = {Path(item["log"]).stem: item for item in report["receipted_details"]}
    require(set(details) == set(provenance) == {"chunk-01", "chunk-02", "chunk-03", "chunk-04", "chunk-47"},
            "unexpected set of credited chunks")
    seen = set()
    modes = Counter()
    total_leaves = 0
    with TemporaryDirectory() as tmp:
        directory = Path(tmp) / "input"
        subprocess.run([sys.executable, "-B", str(AUDIT / "direct/direct.py"), str(BUNDLE),
                        str(directory), "--chunks", "48"], check=True)
        require(read(directory / "inventory.json") == inventory, "regenerated schedule differs")
        require(len(inventory["chunks"]) == report["scheduled_chunks"] == 48, "unexpected schedule size")
        for entry in inventory["chunks"]:
            source = directory / entry["file"]
            chunk = source.stem
            if chunk not in details:
                continue
            detail = details[chunk]
            rec_path = HERE / "receipts" / (chunk + ".json")
            rec = read(rec_path)
            origin = provenance[chunk]
            require(digest(rec_path) == origin["published_sha256"], f"published receipt differs: {chunk}")
            if origin["removed_fields"]:
                require(set(origin["removed_fields"]) == {"parent", "process"}
                        and all(key not in rec for key in origin["removed_fields"]),
                        f"unexpected receipt redactions: {chunk}")
            else:
                require(digest(rec_path) == origin["original_sha256"], f"original receipt differs: {chunk}")
            log = HERE / "logs" / (chunk + ".txt")
            require(rec["exit"] == 0 and rec.get("file", rec.get("chunk")) == entry["file"],
                    f"exit receipt does not identify a successful run: {chunk}")
            require(digest(log) == rec["log_sha256"] == detail["sha256"], f"log digest differs: {chunk}")
            require(digest(source) == entry["sha256"], f"input differs: {chunk}")
            if "sha256" in rec:
                require(rec["sha256"] == entry["sha256"], f"receipt input differs: {chunk}")
            inputs = source.read_text(encoding="ascii").splitlines()
            lines = log.read_text(encoding="ascii").splitlines()
            require(len(inputs) == len(lines) == entry["pieces"] == detail["pieces"], f"row count: {chunk}")
            leaves, elapsed = 0, 0
            local_modes = Counter()
            for data, result in zip(inputs, lines):
                piece, mode, branch, *args = data.split("\t")
                cells = result.split("\t")
                require(len(cells) == 4 and cells[:3] == [piece, mode, "true"]
                        and re.fullmatch(r"[0-9]+", cells[3]), f"invalid Lean result: {piece}")
                require(piece not in seen, f"duplicate result: {piece}")
                seen.add(piece)
                goal = goals[piece]
                tree = args[6]
                require(len(args) == 7 and (mode, branch, [int(n) for n in args[:6]]) ==
                        (goal["mode"], goal["branch"], goal["box"])
                        and sha256(tree.encode("ascii")).hexdigest() == goal["tree_sha256"]
                        and tree.count("L") == goal["leaves"], f"compiled goal differs: {piece}")
                local_modes[mode] += 1
                leaves += goal["leaves"]
                elapsed += int(cells[3])
            require(local_modes == detail["by_predicate"] and leaves == entry["leaves"] == detail["leaves"],
                    f"per-chunk counts differ: {chunk}")
            if "predicate_time_ms" in rec:
                require((rec["pieces"], rec["leaves"], rec["predicate_time_ms"]) ==
                        (len(inputs), leaves, elapsed), f"receipt totals differ: {chunk}")
            total_leaves += leaves
            modes.update(local_modes)
    summary = {"pieces": len(seen), "leaves": total_leaves, "by_predicate": dict(modes)}
    require(summary == report["receipted_distinct"] and len(details) == report["receipted_chunks"] == 5,
            "credited total differs")
    print(f"Matched 5/48 completed chunks, {len(seen)}/902 distinct results and {total_leaves:,} leaves"
          f" ({modes['fast']} fastPass, {modes['pass']} pass).")


if __name__ == "__main__":
    main()
