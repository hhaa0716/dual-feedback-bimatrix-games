"""Exact arithmetic for the short transient and the integrated slope bound."""

from fractions import Fraction as F
from math import factorial


rho = F(1, 4)
moving = 1 - rho
cut = F(3, 16)
mass = F(2499, 2500)


def check(log_k, horizon_bits, mu_bits):
    K = 3 * 2**log_k
    rounding = F(1, 200 * 2**mu_bits)
    shift = F(1, 7 * K) + rounding
    sigma = F(99, 500)
    drop = F(3, 20)
    low = sigma / (1 - sigma)
    high = 1 / sigma - 1 - rho
    scale = 2 * moving / sigma
    intercept = 1 + rho
    peak = intercept + low
    zero = (1 + intercept / high) / scale
    assert zero <= cut and (K * cut).denominator == 1

    # Integral of the two affine pieces with their zero truncation.
    area = (intercept + low / 2 + intercept**2 / (2 * high)) / scale
    first_trapezoid = (peak + intercept) / (2 * scale)
    last_triangle = (zero - 1 / scale) * intercept / 2
    assert area == first_trapezoid + last_triangle

    right_sum = area - peak * (shift + F(1, K))
    slope_gain = moving * (mass * right_sum - cut * rounding / sigma)
    assert area == F(50315133, 241402000)
    assert slope_gain > F(5, 32) > drop
    assert (1 - sigma) * drop < 1
    assert 1 / F(1, 5) - 1 - rho - drop > F(1, 4)
    assert K * (1 - cut) >= 10
    early = 108 / (F(2**horizon_bits) * 64**10)
    assert early < F(1, 10**20)
    print(f"K=3*2^{log_k}: slope gain >= {slope_gain} > 5/32 > 3/20")
    print(f"warm-up cost < {early} < 10^-20")


if __name__ == "__main__":
    assert sum(F(8**k, factorial(k)) for k in range(21)) > 2500
    check(56, 30, 24)
    check(72, 36, 30)
