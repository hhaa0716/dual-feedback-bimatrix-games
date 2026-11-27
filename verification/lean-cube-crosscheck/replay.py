"""Replay the exported Lean expressions on all boxes of the published integer trace."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SCALE = 2**40
EXPECTED = {
    "checked": 96236,
    "base": 57360,
    "fallback": 2573,
    "bin": 36303,
    "require_refinement": 0,
    "max_selected_upper": -1099537,
    "no_greater_than_record": 93979,
    "greater_than_record": 2257,
    "max_selected_minus_record": 35,
}
HASHES = {
    "trace": "afc933a43c0b1169c935ed90cc4c5584fb70b251e96643dd48b8b1f53b10c21a",
    "programs": "00cd77f0b82088f0248bd82bc5cc68215840562b786ff360b7b156ff5c90ebce",
    "interval_source": "ab4ad025e9e49d0b0c361bc8666740c384dba0dca50c8d43e86223bc1efd6a94",
}


def check_hash(data, name):
    actual = hashlib.sha256(data).hexdigest()
    if actual != HASHES[name]:
        raise ValueError(f"{name} SHA-256 {actual}, expected {HASHES[name]}")


def write_boxes(trace, destination):
    cuts = (SCALE // 4, 3 * SCALE // 4, 7 * SCALE // 8, SCALE, 15 * SCALE // 8, 4 * SCALE)
    full = (SCALE // 4, 4 * SCALE)
    stack = [(i, [(cuts[i], cuts[i + 1]), full, full]) for i in range(5)]
    counts = [0] * 5
    with destination.open("w", encoding="ascii", newline="\n") as stream:
        for record in trace.decode("ascii").splitlines():
            tag, argument = record.split()
            value = int(argument)
            branch, box = stack.pop()
            if tag == "L":
                fields = [branch, *(end for interval in box for end in interval), value]
                print(*fields, file=stream)
                counts[branch] += 1
            elif tag == "S" and 0 <= value < 3:
                lo, hi = box[value]
                mid = (lo + hi) // 2
                if not lo < mid < hi:
                    raise ValueError("Empty subdivision")
                low, high = box.copy(), box.copy()
                low[value], high[value] = (lo, mid), (mid, hi)
                # The preorder trace visits the high child first.
                stack.extend([(branch, low), (branch, high)])
            else:
                raise ValueError(f"Unknown record {record!r}")
    if stack or counts != [7806, 1212, 3915, 78956, 4347]:
        raise ValueError(f"Incomplete tree or wrong leaf counts {counts}")
    return counts


def replay(compiler, export_from_lean):
    trace = gzip.decompress((ROOT / "kernel-replay/cube-trace.txt.gz").read_bytes())
    check_hash(trace, "trace")
    source = (HERE.parent / "trajectory/proof198520/cube.cpp").read_bytes()
    check_hash(source, "interval_source")
    main_signature = "int main() {"
    prefix, separator, _ = source.decode("utf-8").partition(main_signature)
    if not separator:
        raise ValueError("Missing C++ main")
    with tempfile.TemporaryDirectory() as scratch:
        build = Path(scratch)
        programs = build / "programs.dag"
        snapshot = gzip.decompress((HERE / "programs.dag.gz").read_bytes())
        check_hash(snapshot, "programs")
        if export_from_lean:
            subprocess.run(["lake", "env", "lean", "--run", str(HERE / "ExportPrograms.lean"),
                            str(programs)], cwd=ROOT / "formalization", check=True)
            if programs.read_bytes() != snapshot:
                raise ValueError("Lean output differs from the archived programs")
        else:
            programs.write_bytes(snapshot)
        inputs = build / "leaf-inputs.txt"
        roots = write_boxes(trace, inputs)
        cpp = build / "crosscheck.cpp"
        cpp.write_text(prefix + (HERE / "dag_driver.cpp.inc").read_text(encoding="utf-8"),
                       encoding="utf-8", newline="\n")
        executable = build / "crosscheck.exe"
        subprocess.run([compiler, "-std=c++17", "-O2", "-ftrapv", str(cpp),
                        "-o", str(executable)], check=True)
        run = subprocess.run([str(executable), str(programs), str(inputs)], cwd=build,
                             stdout=subprocess.PIPE, text=True, check=True)
        fields = dict(token.split("=", 1) for token in run.stdout.split())
        fields.pop("sec")
        counts = {key: int(value) for key, value in fields.items()}
        counts["greater_than_record"] = counts["checked"] - counts["no_greater_than_record"]
        if counts != EXPECTED or (build / "dag-refine.txt").stat().st_size:
            raise ValueError(f"Unexpected replay result {counts}")
    return {"input_sha256": HASHES, "leaves_by_root": roots, "scale": SCALE,
            "threshold": -1099512, "result": counts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cxx", default="g++", help="C++17 compiler with signed 128-bit integers")
    parser.add_argument("--export-from-lean", action="store_true",
                        help="regenerate the 40 expressions from the built formalization project")
    parser.add_argument("--record", type=Path, help="save the same path-independent JSON report")
    args = parser.parse_args()
    output = json.dumps(replay(args.cxx, args.export_from_lean), indent=2) + "\n"
    if args.record:
        args.record.write_text(output, encoding="utf-8", newline="\n")
    print(output, end="")
