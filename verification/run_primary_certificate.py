"""Rebuild and replay the 0.19874 single-threshold certificate from source."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from check_certificate_binding import check


def main():
    check()
    here = Path(__file__).resolve().parent / "cert-19874"
    compiler = shutil.which("g++")
    if not compiler:
        raise SystemExit("Install a C++17 GCC with signed __int128 and SSE2 support.")
    subprocess.run([sys.executable, "-I", str(here / "verify_transfer.py"), str(here / "transfer_19874.json")], check=True)
    with tempfile.TemporaryDirectory() as temp:
        for source, flags, args in [
            ("cube_19874.cpp", ["-O2", "-ftrapv"], []),
            ("binary_19874.cpp", ["-O3", "-fno-fast-math", "-ffp-contract=off",
              "-frounding-math", "-msse2", "-mfpmath=sse"], [str(here/"binary_19874.txt")]),
        ]:
            checker = Path(temp) / (Path(source).stem + ".exe")
            subprocess.run([compiler, "-std=c++17", *flags, str(here/source), "-o", str(checker)],check=True)
            subprocess.run([str(checker), *args],check=True)


if __name__ == "__main__":
    main()
