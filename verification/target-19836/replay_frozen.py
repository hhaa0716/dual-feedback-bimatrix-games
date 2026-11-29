"""Build one frozen C++ checker and replay its 80 closed root boxes.

Put this file in the same directory as the generated C++ files. It uses
the Python standard library and a C++17 compiler with GNU __int128.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def run(mode, jobs, cxx):
    src = "cover.cpp" if mode == "binary" else "check.cpp"
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "proof.exe"
        opts = ["-std=c++17", "-O2", "-fno-fast-math", "-ffp-contract=off",
                "-frounding-math"]
        if mode == "integer":
            opts = ["-std=c++17", "-O3", "-ftrapv"]
        subprocess.run([cxx, *opts, str(HERE / src), "-o", str(exe)], check=True)
        def check_root(j):
            cmd = [str(exe)]
            if mode == "binary":
                cmd.append(str(HERE / "cover.cfg"))
            report = subprocess.run([*cmd, str(j)], check=True, capture_output=True,
                                    text=True).stdout
            if mode == "binary":
                match = re.search(r"nodes=(\d+) leaves=(\d+) worst=(\S+)", report)
            else:
                match = re.search(r"processed=(\d+) certified_leaves=(\d+)"
                                  r".*?remaining=0 max_certified_bound=(\S+)", report)
            if not match:
                raise ValueError(f"Missing completion report from root {j}: {report}")
            nodes, leaves = int(match[1]), int(match[2])
            endpoint = F(match[3])
            cutoff = F("-1e-7") if mode == "binary" else F("-8e-8")
            if nodes != 2*leaves-1 or endpoint > cutoff:
                raise ValueError(f"Invalid bound from root {j}: {report}")
            print(f"{mode} root {j}: {leaves} leaves; upper {endpoint}", flush=True)
            return leaves, endpoint
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows = list(pool.map(check_root, range(80)))
    print(mode, "80/80 roots; leaves", sum(n for n, _ in rows),
          "maximum upper bound", max(x for _, x in rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["binary", "integer"])
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--cxx", default="g++")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 80:
        parser.error("--jobs must be between 1 and 80")
    run(args.mode, args.jobs, args.cxx)
