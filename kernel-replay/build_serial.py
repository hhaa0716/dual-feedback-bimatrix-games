"""Submit the generated, independent proof modules to Lake in series."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--start", type=int, default=0)
    cli.add_argument("--stop", type=int, default=2903)
    args = cli.parse_args()
    if not 0 <= args.start <= args.stop <= 2903:
        cli.error("require 0 <= start <= stop <= 2903")
    if not (HERE / "KernelForest" / "Finish.lean").exists():
        cli.error("generate the forest first with python -B prepare.py")
    for i in range(args.start, args.stop):
        target = f"+KernelForest.CheckedPart{i:04d}"
        print(f"[{i + 1}/2903] {target}", flush=True)
        subprocess.run(["lake", "build", target], cwd=HERE, check=True)
    if args.start == 0 and args.stop == 2903:
        subprocess.run(["lake", "build"], cwd=HERE, check=True)
