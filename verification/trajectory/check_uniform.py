"""Finite rational checks for the bound uniform over anchors and scale weights.

These checks concern the common-sequence relaxation. They do not run the game
algorithm. The pointwise proof, rather than any finite menu of test weights,
is what gives the result for arbitrary integrable densities.
"""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path


bounded_pow = run_path(str(Path(__file__).with_name("check_selector_overlap.py")))["bounded_pow"]


def tests_for_anchor(K, first_rate, s, rho, z=None):
    lam, a = 1 - s/(1-s), 1 - rho
    if z is None:
        P = Q = (1 + lam)/2
        x, h = 0, 1/(2*a)
    else:
        assert z*z == rho
        P, Q, x, h = 1, lam, 1 - lam*(1-z)/z, 1/(1+z)
    assert F(1,2) <= h <= F(2,3) and 0 <= x <= P <= 1 and 0 <= Q <= 1
    assert P - x == a*h*(P+Q-x)

    nearest = int(K*h + F(1,2))
    assert 1 <= nearest < K
    inverse = 4 * 64**(nearest-1) / first_rate
    switch = -(-inverse.numerator // inverse.denominator)
    intervals = []
    for i in range(K):
        p = first_rate / 64**i
        lo, hi = bounded_pow(1-p, switch)
        intervals.append((1-hi, 1-lo))
    # Include h itself and a narrow neighbourhood to test densities concentrated
    # near the splitting point. Every interval is contained in one scale cell.
    radius = F(1, 103*K)
    edges = sorted({*(F(i,K) for i in range(K+1)), h-radius, h, h+radius})
    pieces = []
    for l, r in zip(edges, edges[1:]):
        mid = (l+r)/2
        i = int(K*mid)
        step = int(mid < h)
        lo, hi = intervals[i]
        pieces.append((l,r,step,lo-step,hi-step))

    l1 = sup = F(0)
    for l,r,_,lo,hi in pieces:
        e = max(abs(lo), abs(hi))
        l1 += (r-l)*e
        sup = max(sup, max(abs(l-h), abs(r-h))*e)
    assert l1 <= F(9,14*K) and sup <= F(1,2*K)

    optimum = (2-12*s+9*s*s)/(4*(1-s))
    for base in (lambda u: 1, lambda u: int(abs(u-h)<radius),
                 lambda u: int(u<h), lambda u: int(u>h),
                 lambda u: 1+int(u*31)%5):
        raw = [base((l+r)/2) for l,r,*_ in pieces]
        total = sum((r-l)*w for (l,r,*_),w in zip(pieces,raw))
        assert total > 0
        G, ideal, witness_lo, witness_hi = F(0), F(0), F(0), F(0)
        for (l,r,step,lo,hi), w in zip(pieces,raw):
            mass = (r-l)*w/total
            next_G = G + mass
            # Primitive of G+ug is uG: no quadrature of A_g or B_g.
            integral = r*next_G - l*G
            A, B = mass - a*integral, a*(r-l-integral)
            ideal += A*(x+(P-x)*step) + B*Q*step
            coefficient = A*(P-x) + B*Q
            witness_lo += min(coefficient*lo, coefficient*hi)
            witness_hi += max(coefficient*lo, coefficient*hi)
            G = next_G
        assert G == 1 and ideal - (2+rho)*s >= optimum
        difference = max(abs(witness_lo), abs(witness_hi))
        assert difference <= F(23,14*K)
    return 5


def main():
    count = 0
    for K in (3,6,9,12):
        for s in (F(1,100), F(19853,100000), F(1,5)):
            for p in (F(1,2), F(1,7)):
                for rho in (F(0), F(1,7), F(1,4)):
                    count += tests_for_anchor(K,p,s,rho)
                for z in (F(1,2),F(5,8),F(4,5),F(1)):
                    count += tests_for_anchor(K,p,s,z*z,z)
    assert F(23,35*(3*2**56)) < F(31,10**19)
    print(f"{count} shared-sequence witness and norm checks passed; "
          "includes densities concentrated at the scale split.")


if __name__ == "__main__":
    main()
