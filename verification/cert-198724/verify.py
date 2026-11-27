"""Rebuild and run both all-domain certificates for the general bimatrix bound."""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import tempfile

from check_certificate_binding import validate
from verify_transfer import audit


HERE = Path(__file__).resolve().parent
# Positive denominators below encode upper acceptance cutoffs -1/denominator.
CASES = {"0.198724": 100000, "0.198725": 100000, "0.198730": 40000}


def substitute(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"Expected exactly one fixed-point source marker: {old}")
    return source.replace(old, new)


def run(target):
    bound_den = CASES[target]
    cutoff = -F(1, bound_den)
    s = F(target)
    delta = F(1, 5) - s
    design = json.loads((HERE / "transfer_19874.json").read_text(encoding="utf8"))
    pairs = [tuple(map(int, line.split()))
             for line in (HERE / "binary_19874.txt").read_text(encoding="utf8").splitlines()]
    source = (HERE / "cube_19874.cpp").read_text(encoding="utf8")
    validate(design, pairs, source)
    design["s"] = str(s)
    B = 10 * delta / (7 + 15 * delta)
    A = B + delta * (33 + 35 * delta) / (16 * (7 + 15 * delta))
    total = audit(design)[-2]
    if bound_den == 100000:
        # Manuscript: the original log-dependent term is
        # 600 * sqrt((1 + ln K) / K). audit() proves ln 2 < .7 and ln 3 < 1.1.
        K = 3 * 2 ** 56
        better_root = F(15, 2 ** 30)
        assert (1 + F(11, 10) + 56 * F(7, 10)) / K < better_root ** 2
        total -= 600 * (F(1, 2 ** 25) - better_root)
    assert total < -cutoff
    print(f"Total full-information error < {-cutoff}; exact positive slack "
          f"{-cutoff-total} ({float(-cutoff-total):.12g}).", flush=True)

    source = substitute(source, "target 9937/50000", f"target {s}")
    source = substitute(source, "c(17373969,8021600000), qb=c(18,10027)",
                        f"c({A.numerator},{A.denominator}), qb=c({B.numerator},{B.denominator})")
    source = substitute(source, "constexpr int N = 12", "constexpr int N = 24")
    source = substitute(source, "target_den = 40000", f"target_den = {bound_den}")
    pairs[:2] = [(q.numerator, q.denominator) for q in (delta, cutoff)]
    if any(abs(n) >= 2**31 or not 0 < d < 2**31 for n, d in pairs):
        raise ValueError("Rational exceeds the binary64 configuration reader's integer type")
    with tempfile.TemporaryDirectory(prefix="dual-cube-", dir=HERE) as temp:
        directory = Path(temp)
        fixed = directory / "fixed.cpp"
        cfg = directory / "parameters.txt"
        fixed.write_text(source, encoding="utf8")
        cfg.write_text("".join(f"{n} {d}\n" for n, d in pairs), encoding="utf8")
        for name, cpp, flags, args in [
            ("fixed", fixed, ["-ftrapv"], []),
            ("binary64", HERE / "binary_19874.cpp", ["-fno-fast-math", "-ffp-contract=off"], [cfg]),
        ]:
            exe = directory / (name + ".exe")
            subprocess.run(["g++", "-std=c++17", "-O2", *flags, cpp, "-o", exe], check=True)
            subprocess.run([exe, *args], check=True)
    print(f"PASS: {target}, two complete three-dimensional covers.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions; remove -O/PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", choices=CASES, default="0.198724")
    run(parser.parse_args().target)
