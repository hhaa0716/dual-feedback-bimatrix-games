"""Verify the 3536/17811 certificate from the distributed 0.198530 sources.

By default check both rational ledgers and all source/configuration bindings.
With --full, also compile and run both complete interval proofs and compare
their values at 273 rational points (309 branch configurations). Requires
Python 3.10+; --full additionally requires g++ with __int128 and SSE2.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
TARGET = F(3536, 17811)
BOUND = F(1, 10**6)


def converted(source, destination):
    manifest = json.loads((HERE / "constant_delta.json").read_text("utf-8"))
    for name, item in manifest.items():
        original = (source/name).read_bytes()
        assert sha256(original).hexdigest() == item["source_sha256"], name
        result = original
        if item["edits"]:
            lines = original.decode("utf-8").replace("\r\n", "\n").splitlines(keepends=True)
            for edit in reversed(item["edits"]):
                i = edit["line"]-1
                assert lines[i:i+len(edit["old"])] == edit["old"], (name, i+1)
                lines[i:i+len(edit["old"])] = edit["new"]
            result = "".join(lines).encode("utf-8")
        assert sha256(result).hexdigest() == item["new_sha256"], name
        (destination/name).write_bytes(result)

    original_design = json.loads((source/"design.json").read_text("utf-8"))
    design = json.loads((destination/"design.json").read_text("utf-8"))
    assert F(original_design["s"]) == F(19853, 100000)
    assert design == dict(original_design, s=str(TARGET))
    cfg = (destination/"binary.cfg").read_text("utf-8").splitlines()
    assert cfg[2:] == (source/"binary.cfg").read_text("utf-8").splitlines()[2:]
    assert F(*map(int,cfg[0].split())) == F(1,5)-TARGET
    assert F(*map(int,cfg[1].split())) == -BOUND
    assert (destination/"binary.cpp").read_bytes() == (source/"binary.cpp").read_bytes()


def run(directory, filename):
    proc = subprocess.run([sys.executable, "-B", "-X", "utf8", filename],
                          cwd=directory, capture_output=True)
    out = proc.stdout.decode("utf-8")
    sys.stdout.write(out)
    if proc.returncode:
        sys.stderr.write(proc.stderr.decode("utf-8", errors="replace"))
        raise SystemExit(proc.returncode)
    return out


def check_full_output(text):
    flo = re.search(r"binary64-nextafter, N=24 nodes=(\d+) leaves=(\d+) worst=(\S+)",text)
    fixed = re.search(r"processed=(\d+) certified_leaves=(\d+).*remaining=0 "
                      r"max_certified_bound=(-?\d+)/(\d+)",text)
    assert flo and fixed
    # Independent of the order used to explore valid subboxes: five roots
    # and a full binary tree yield nodes = 2*leaves - 5.
    for match in (flo, fixed):
        assert int(match[1]) == 2*int(match[2])-5 and int(match[2]) > 0
    assert F(flo[3]) < -BOUND
    assert F(int(fixed[3]), int(fixed[4])) <= -BOUND


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--source", type=Path, default=HERE.parent/"br-update/tuned")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so all exact assertions are checked")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        converted(args.source, directory)
        run(directory, "check_tuned.py")
        ledger = runpy.run_path(str(directory/"ledger.py"))
        design = json.loads((directory/"design.json").read_text("utf-8"))
        assert ledger["moments"](TARGET, "short") == (
            F(29540142763,11144346190956), F(22321095109,13930432738695))
        curvature, error = ledger["native_ledger"](design, "short")
        assert curvature < -2*F(33,200) and error < F(5463,10**11) < BOUND
        ledger["verify"]()
        if args.full:
            run(directory, "check_published_points.py")
            check_full_output(run(directory, "replay.py"))
    print("3536/17811: exact parameter and finite-error checks passed"
          + ("; both continuous-domain bounds passed." if args.full else "."))


if __name__ == "__main__":
    main()
