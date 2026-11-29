"""Check the archived audit, or repeat it against a completed local Lean build."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
BUNDLE = HERE.parents[1] / "formalization-19835"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def reachable(root, modules):
    found = set()
    pending = [root]
    while pending:
        name = pending.pop()
        if name in found:
            continue
        found.add(name)
        pending.extend(dep for dep in modules[name]["imports"] if dep in modules)
    return found


def check_archive():
    closure_file = BUNDLE / "closure.json"
    receipts_file = BUNDLE / "audit" / "receipts.json"
    manifest = read_json(closure_file)
    receipts = read_json(receipts_file)
    report = read_json(HERE / "report.json")
    counts = read_json(HERE / "scope-counts.json")
    modules = manifest["modules"]
    require(report["complete"] and report["exit"] == 0 and
            report["native_boolean_reexecuted"] is False, "Unexpected audit status")
    require(report["input_record_sha256"] == sha256(receipts_file), "Different input receipts")
    require(report["closure_sha256"] == receipts["closure_sha256"] == sha256(closure_file),
            "Different project closure")
    require(report["cluster_harness_sha256"] == sha256(HERE / "ProjectKernel.lean"),
            "Different Lean replay harness")
    require(report["kernel_transcript_sha256"] == sha256(HERE / "kernel.txt"),
            "Different archived transcript")
    require(report["project"] == (HERE / "modules.txt").read_text().splitlines() == list(modules),
            "Different project module list")
    require(set(modules) == set(receipts["modules"]), "Different receipted module list")
    for name, metadata in modules.items():
        source = (BUNDLE / "src").joinpath(*name.split(".")).with_suffix(".lean")
        require(sha256(source) == metadata["sha256"], f"Source hash mismatch for {name}")
    boundary = sorted({dep for module in modules.values() for dep in module["imports"]
                       if dep not in modules})
    require(boundary == report["bases"] and len(boundary) == 59, "Different external imports")
    all_games = reachable("New35.AllGames", modules)
    corner = reachable("Feedback35.CornerObstruction", modules)
    require((len(all_games), len(corner), len(all_games & corner)) == (406, 6, 3) and
            all_games | corner == set(modules), "Different root dependency sets")
    require(counts == {"modules": 409, "distinct": 18326, "duplicates": 26,
                       "checked_by_lean_replay": 18310, "partial": 16, "unsafe": 0},
            "Unexpected declaration totals")
    print("Archive verified: 409 project modules, 59 external imports, 18,310 eligible declarations.")
    return manifest, receipts, counts


def object_file(root, name):
    return root.joinpath(*name.split(".")).with_suffix(".olean")


def check_local_replay(directory, manifest):
    local = read_json(directory / "report.json")
    rebuilt = set(local["rebuilt"])
    borrowed = set(local["borrowed"])
    require(local["completed"] and local["public_commit"] == manifest["public_commit"] and
            local["roots"] == manifest["roots"], "Incomplete or unrelated local build")
    require(rebuilt.isdisjoint(borrowed) and rebuilt | borrowed == set(manifest["modules"]),
            "Local build has a different module set")
    objects = directory / "olean"
    for name in rebuilt:
        require(object_file(objects, name).is_file(), f"Missing compiled module {name}")
    for name, digest in local["borrowed"].items():
        require(sha256(object_file(objects, name)) == digest, f"Borrowed object changed for {name}")
    return objects


def rerun(args, manifest, receipts, expected_counts):
    if args.replay_dir:
        objects = check_local_replay(args.replay_dir.resolve(), manifest)
    else:
        objects = args.objects.resolve()
        expected_files = {object_file(objects, name) for name in receipts["modules"]}
        require(set(objects.rglob("*.olean")) == expected_files, "Different archived object inventory")
        for name, row in receipts["modules"].items():
            path = object_file(objects, name)
            require(sha256(path) == row["object_sha256"], f"Archived object hash mismatch for {name}")
            require(not any(path.with_suffix(suffix).exists()
                            for suffix in (".olean.server", ".olean.private")),
                    f"Unreceipted companion object for {name}")
    executable = shutil.which(args.lean)
    require(executable, f"Cannot locate Lean executable {args.lean}")
    # Preserve the executable name of the elan shim while changing directory.
    lean = os.path.abspath(executable)
    version = subprocess.check_output([lean, "--version"], cwd=BUNDLE, text=True)
    require("version 4.33.1," in version and "819816b2e0a3" in version, "Different Lean version")
    library_paths = [str(objects)]
    for package in read_json(BUNDLE / "lake-manifest.json")["packages"]:
        directory = args.packages.resolve() / package["name"]
        rev = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True)
        require(rev.strip() == package["rev"], f"Different dependency revision for {package['name']}")
        library = directory / ".lake" / "build" / "lib" / "lean"
        if library.is_dir():
            library_paths.append(str(library))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(library_paths))
    command = [lean, "-j1", "-DwarningAsError=true", "-R", str(HERE)]
    transcript = subprocess.check_output(command + [str(HERE / "ProjectKernel.lean")],
                                         cwd=BUNDLE, env=env, text=True, encoding="utf8")
    require(transcript.splitlines() == (HERE / "kernel.txt").read_text().splitlines(),
            "Replay transcript differs from archive")
    print(transcript.rstrip(), flush=True)
    census = subprocess.check_output(command + ["--run", str(HERE / "CountScope.lean"),
                                                str(HERE / "modules.txt")],
                                     cwd=BUNDLE, env=env, text=True, encoding="utf8")
    require(json.loads(census) == expected_counts, "New declaration census differs from archive")
    print("New replay and census agree with the archive.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay-dir", type=Path, help="completed output directory of replay.py")
    mode.add_argument("--objects", type=Path, help="object directory matching all archived receipts")
    parser.add_argument("--packages", type=Path, default=BUNDLE / ".lake" / "packages")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    manifest, receipts, counts = check_archive()
    if args.replay_dir or args.objects:
        rerun(args, manifest, receipts, counts)


if __name__ == "__main__":
    main()
