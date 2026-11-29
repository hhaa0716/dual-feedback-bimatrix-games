"""Rational checks of the asymmetric support reduction and its low corner."""
from fractions import Fraction as F
from itertools import product


def score_at_corner(s):
    ell, r = s / (1 - s), F(1, 5)
    k = 4 * ell
    A = 5 * (r - s) / 4
    B = r - k * s
    drop = F(3, 4) - k * (1 - ell)
    value = -F(1, 1280) + A / 4 + B / 16 - drop / 64
    assert value == (1 - 6*s + 5*s*s - s**3) / (16*(1-s)**2)
    return value


def audit_support(s):
    ell = s / (1 - s)
    k = 4 * ell
    M = 1 / s - F(5, 4)
    b = 4 * ell / 5
    d = F(3, 4) - k * (1 - ell)
    assert 0 <= d and M <= 4*k and ell / k == F(1, 4)
    assert 0 < b < F(1, 5)
    directions = [F(i, 8) for i in range(-2, 25)]
    weights = [F(i, 30) for i in range(6, 25)]
    for eta in weights:
        vertices = [(0,0), (1,0), (1,1-b/eta),
                    (1-b/(1-eta),1), (0,1)]
        for U, V in product(directions, repeat=2):
            p,t = max(U, F(0)), max(V, F(0))
            q = k*t
            support = p + q - b*min(p/(1-eta),q/eta)
            actual = max(U*x + k*V*y for x,y in vertices)
            assert actual == support
            gain = p + t - min(p,t)/4 - support
            base = (1-k)*t - min(p,t)/4 + ell*min(p,q)
            assert base == d*t + max(t-p,F(0))/4 - ell*max(q-p,F(0))
            assert gain >= base >= d*t + (F(1,4)-ell)*max(t-p,F(0))
            if eta <= F(1,2):
                residual = min(3*q/4, 5*max(F(0),p-q)/4)
            else:
                residual = min(3*p/4, 5*max(F(0),q-p)/4)
            assert gain >= base + b*residual


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    s = F(".19835")
    audit_support(s)
    corner = score_at_corner(s)
    assert corner == F(-9520132063,82258268480000)
    lo,hi = F(".1980622641951617"),F(".1980622641951618")
    assert score_at_corner(lo) > 0 > score_at_corner(hi)
    print("support and admissible slopes checked; corner =",corner,float(corner))
    print("smaller local zero strictly between", lo, "and", hi)
