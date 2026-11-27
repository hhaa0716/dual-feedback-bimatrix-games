"""Exact rational verification of the two-level scalar-filter obstruction.

The time horizon is handled analytically by ratios of time constants.
No simulation of the enormous game algorithm is used.
"""
from fractions import Fraction as F
from math import isqrt


def sqrt_bounds(x):
    scale = 10**12
    numerator = isqrt(x.numerator * scale**2 // x.denominator)
    lo, hi = F(numerator, scale), F(numerator + 1, scale)
    assert lo**2 <= x < hi**2
    return lo, hi


def head_integral(x, v, f, A, B):
    """Direct integral of the upper-envelope support function on the head."""
    end = F(2, 3)
    weight = 3*f/4
    def first(t):
        return weight * (1-3*t/2)
    def second(t):
        return F(3, 4)*(v/2+weight*x*(end-2*t))
    # Between the zeros of Y and Y-X the maximizing box vertex is constant.
    boundaries = {F(0), end}
    for fun in (second, lambda t: second(t)-first(t)):
        low, high = fun(F(0)), fun(end)
        if low*high < 0:
            boundaries.add(end * low/(low-high))
    vertices = [(F(0),F(0)),(F(1),F(0)),(F(0),F(1)),
                (F(1),F(3,4)),(F(3,4),F(1))]
    def support(t):
        return max(a*first(t)+b*second(t) for a,b in vertices)
    cuts = sorted(boundaries)
    integral = sum(x*(right-left)*(support(left)+support(right))/2
                   for left,right in zip(cuts,cuts[1:]))
    return integral - (F(1,4)-A)*(f*x+v)/2 - (F(1,5)-B)*(f*x*x+v*v)/2


def main():
    delta = F(1, 689)
    small, mean, large = F(15, 14), F(10, 7), F(11, 7)
    small_prob = (large-mean)/(large-small)
    assert small_prob == F(2, 7)
    B = 10*delta/(7+15*delta)
    A = B + delta*(33+35*delta)/(16*(7+15*delta))
    gate_cap = lambda x: min(F(9,5), 1+F(4,5)*(x-F(7,8)))
    assert gate_cap(small) == F(81,70)
    assert mean >= max(small,2-small)*gate_cap(small)
    assert mean < large and mean > (2-large)*gate_cap(large)
    alpha = small/16 - small**2/10 + (A*small+B*small**2)/2
    beta = -mean/8 + mean*small/4 - mean**2/10 + (A*mean+B*mean**2)/2
    scale = 1 + 1/(large-1)
    a = large/8+(3*large**2+(large-2)**2*scale)/64-large**2/10+(A*large+B*large**2)/2
    b = mean**2*(4+1/(large-1))/64
    e = -mean/8+(6*mean*large+2*mean*(large-2)*scale)/64-mean**2/10+(A*mean+B*mean**2)/2
    for j in range(11):
        for x in (small, large):
            f = 1+(gate_cap(x)-1)*F(j,10)
            expected = alpha*f+beta if x == small else a*f+b/f+e
            assert head_integral(x,mean,f,A,B) == expected
    assert alpha < 0 < min(a,b)
    # Downward round the positive constant tail contribution at the low state.
    tail_floor = mean/4 * (3*mean+small-2*sqrt_bounds(2*mean*(mean+small))[1])
    ideal_floor = small_prob*(alpha*gate_cap(small)+beta+tail_floor)
    ideal_floor += (1-small_prob)*(2*sqrt_bounds(a*b)[0]+e)
    assert ideal_floor == F(100700198745423,28583750650000000000)
    K = 3*2**56
    D = large-small
    assert D == F(1,2) and K % 3 == 0
    finite_penalty = 50*(4*D/F(64**10) + 2*D*20/K)
    realized_floor = ideal_floor-finite_penalty
    assert realized_floor > F(352,10**8)
    print("target", F(1,5)-delta, "gate cap at low state", gate_cap(small))
    print("22 head integrals exact; ideal lower bound", ideal_floor)
    print("finite-time lower bound", realized_floor, ">", F(352,10**8))


if __name__ == "__main__":
    main()
