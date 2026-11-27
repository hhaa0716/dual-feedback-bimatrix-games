"""Exact two-point barriers for the exact joint tail and all admissible gates.
Uses Python 3 standard library. Opposite sides of every radical are certified
by rational squares. The two witnessing distributions and rational trial cutoffs are given explicitly.
"""
from fractions import Fraction as Q
from math import isqrt


def sqrt_bounds(x):
    scale = 10**14
    n = isqrt((x.numerator * scale**2) // x.denominator)
    lo, hi = Q(n, scale), Q(n+1, scale)
    assert lo**2 <= x < hi**2
    return lo, hi


def verify(delta, lipschitz, low, high, mean, cut, target):
    # A and B are the exact, uninflated moment-transfer coefficients.
    B = 10*delta/(7+15*delta)
    A = B+delta*(33+35*delta)/(16*(7+15*delta))
    V = Q(5,6144)/(1-5*B)
    def gate_max(z):
        if z <= Q(7,8):
            return Q(1)
        return Q(9,5) if lipschitz is None else min(Q(9,5),1+lipschitz*(z-Q(7,8)))
    L, H = gate_max(low), gate_max(high)
    assert Q(7,8) <= low < mean < high < 2
    # Signs of the two hinge endpoints on the entire gate interval.
    assert mean + (low-2)*L > 0 and mean-low*L > 0
    assert mean + (high-2)*H > 0 and mean-high < 0
    variance_at_low = 4*V if low == Q(7,8) else V
    a0 = low/16-low**2/10+(A*low+B*low**2)/2+variance_at_low
    c0 = -mean/8+mean*low/4-mean**2/10+(A*mean+B*mean**2)/2
    assert a0 < 0
    assert 0<=cut<=1
    tail_lo=((low+mean*cut/(1+cut))*mean*(1-cut)-low*mean)/4
    value_lo = a0*L+c0+tail_lo
    m = 1+1/(high-1)
    a1 = high/8+(3*high**2+(high-2)**2*m)/64-high**2/10+(A*high+B*high**2)/2+V
    b1 = mean**2*(4+1/(high-1))/64
    c1 = -mean/8+(6*mean*high+2*mean*(high-2)*m)/64-mean**2/10+(A*mean+B*mean**2)/2
    assert a1 > 0 and b1 > 0
    # In both rows the unconstrained minimizer sqrt(b1/a1) exceeds 1.
    assert b1 > a1
    if H**2*a1 <= b1:
        value_hi = a1*H+b1/H+c1
        gate_at_high_min_lo = gate_at_high_min_hi = H
    else:
        square_root_lo, _ = sqrt_bounds(a1*b1)
        value_hi = 2*square_root_lo+c1
        gate_at_high_min_lo, gate_at_high_min_hi = sqrt_bounds(b1/a1)
        assert gate_at_high_min_hi <= H
    # Simultaneously attainable pointwise minimizers for these two gate samples:
    # concatenate the linear interpolant through (7/8,1),(low,L),(high,t*) and
    # a constant tail. This verifies the two-point optimization itself is sharp.
    assert L <= gate_at_high_min_lo
    if lipschitz is not None:
        assert gate_at_high_min_hi-L <= lipschitz*(high-low)
    p = (high-mean)/(high-low)
    assert p*low+(1-p)*high == mean
    witness = p*value_lo+(1-p)*value_hi
    assert witness > target
    print(f"s={Q(1,5)-delta} L={lipschitz} weight={p} lower>{target}",
          f"grid lower={float(witness)}")
    return witness


if __name__ == "__main__":
    verify(Q(152,125000),Q(7,10),Q(10,9),Q(19,12),Q(29,20),Q(8,125),Q(6,10**6))
    verify(Q(69,50000),None,Q(7,8),Q(149,100),Q(18,13),Q(107,1000),Q(23,10**6))
    verify(Q(61,50000),Q(7,10),Q(10,9),Q(19,12),Q(29,20),Q(8,125),Q(33,10**6))
