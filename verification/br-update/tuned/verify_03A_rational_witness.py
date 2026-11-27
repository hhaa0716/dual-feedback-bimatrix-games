"""Exact Appendix A ablation at (1.51, 1.53, 1.38). Place beside ledger.py."""
import json
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


def positive(value):
    return max(F(0), value)


def evaluate():
    here = Path(__file__).resolve().parent
    design = json.loads((here / "design.json").read_text(encoding="utf-8"))
    ledger = run_path(str(here / "ledger.py"))
    s = F(design["s"])
    z, u, v = map(F, ("1.51", "1.53", "1.38"))
    mid = F(design["mid"])
    f = 1 + (mid - F(7, 8)) * F(design["slope"]) + (z - mid) * F(design["ending"])

    # Select the Appendix A.1 branches used below at this exact point.
    assert F(7, 8) < mid < z and f < F(design["cap"]) and v < z and v < u
    assert v < f * z and v + f * z > 2 * f
    assert v < f * u and v + f * u > 2 * f
    x = v + f * u
    grid = [positive(((24 - i) * (x - 2 * f) + i * (v - f * u)) / 48)
            for i in range(25)]
    j24 = sum(a + b for a, b in zip(grid, grid[1:])) / (16 * 24)
    head = (f * u - v) / 8 + (3 * x**2 + (x - 2 * f)**2) / (64 * f)
    head += j24 - (f * u**2 + v**2) / 10  # U_gamma = 0 since v < u.
    lam = f / 8 + (3 * (v + f * z) + (v + f * z - 2 * f)) / 32 - f * z / 5 + f / 128

    coeffs = list(map(F, design["coeffs"]))
    knots = [F(i, 4) for i in range(4, 9)]
    potential_p = coeffs[0] * (z - v) + coeffs[1] + coeffs[2] * (z - 1)
    potential_p += sum(c * positive(z - t) for c, t in zip(coeffs[5:10], knots))
    potential_p += sum(c * positive(v - t) for c, t in zip(coeffs[10:15], knots))
    potential_q = coeffs[3] + coeffs[4] * (v - 1) + sum(
        c * (positive(v - t + F(1, 4))**2 - positive(v - t - F(1, 4))**2)
        for c, t in zip(coeffs[17:], knots)
    )
    A, B = ledger["moments"](s, ledger["NATIVE"])
    time_error = ledger["native_ledger"](design, ledger["NATIVE"])[1]
    raw = head - (lam + potential_p) * (u - z) - (F(1, 8) - v / 80 + potential_q) * (z - v)
    raw += (5 * f / 6144) / (1 - 5 * B) + A * x / 2 + B * (f * u**2 + v**2) / 2

    # Compute G_32 without combining its two nonnegative terms.
    low, high, m = 3 * (v - f * u) / 8, 3 * (v + f * u) / 8, 3 * f / 4
    grid = [low + (high - low) * i / 32 for i in range(33)]
    gap_sum = minus_sum = plus_sum = F(0)
    for left, right in zip(grid, grid[1:]):
        a_low = max(F(0), (left - low) / 4, m - 4 * (high - left))
        a_high = min(m, 4 * (right - low), m - (high - right) / 4)
        d_low, d_high = positive(left), positive(right)
        e, q = positive(a_low - d_high), positive(d_low - a_high)
        gap_sum += max(e, q)
        minus_sum += min(3 * d_low / 4, 5 * e / 4)
        plus_sum += min(3 * a_low / 4, 5 * q / 4)
    kappa = F(7, 4) / (2 - s / (1 - s))
    b = s * F(4, 5) / (1 - s)
    without_shared = raw - (2 * u / 96) * (1 - kappa) * gap_sum
    full = without_shared - (2 * u / 96) * kappa * b * min(minus_sum, plus_sum)
    return raw, without_shared, full, time_error


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all exact checks execute.")
    raw, without_shared, full, error = evaluate()
    assert full < -F(1, 100000) < -error < without_shared < 0 < raw
    for name, value in (("no head gains", raw), ("without shared-weight term", without_shared),
                        ("full certificate", full), ("time-error budget", error),
                        ("without shared + error", without_shared + error), ("full + error", full + error)):
        print(f"{name}: {value} = {float(value):.15g}")
