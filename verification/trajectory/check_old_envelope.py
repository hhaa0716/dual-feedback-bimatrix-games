"""Uniform rigid-template barrier and exact endpoints for the G32/J24 envelope.

Usage: python check_old_envelope.py
Only Python's standard library is needed. Every arithmetic operation below
is rational. The given point has zero tail fluctuation (v<u), zero first
kink-vs-z term, and z>7/8, so the displayed branch is everywhere defined.
"""
from fractions import Fraction as F


def pos(t):
    return max(t, F(0))


def derivative_bounds():
    """Fraction bounds used in the proof that H'(s)<0 across [4/21,1/5]."""
    left, right = F(4, 21), F(1, 5)
    denominator_lo, denominator_hi = 2 - 3*right, 2 - 3*left
    kappa_lo = 7*(1-right)/(4*denominator_hi)
    kappa_derivative_hi = 7/(4*denominator_lo**2)
    assert kappa_lo == F(49,50)
    assert kappa_derivative_hi == F(25,28) < 1
    # c' is a positive factor times 4-30s+15s^2. First establish its sign.
    assert F(-2) < 4 - 30*right + 15*left**2
    assert 4 - 30*left + 15*right**2 < 0
    abs_c_derivative_hi = 7*right*2/(8*denominator_lo**3)
    assert abs_c_derivative_hi < F(1,7)
    # Delta'=-kappa-s*kappa'; A'=(5/4)Delta'+M'c+Mc'.
    assert 1/right - F(5,4) > 0 and 1 - 5*right == 0
    assert -F(5,4)*kappa_lo < -1
    assert -kappa_lo + abs_c_derivative_hi < 0
    # Also 0 <= c, B=1/5-kappa*s-c<1/5, so 1/(1-5B) is nonsingular.
    assert denominator_lo > 0 and kappa_lo*left > 0


def H(target):
    s, r = target, F(1, 5)
    z, u = F(627, 500), F(849, 500)
    f = 1 + F(9, 40) + F(13, 20) * (z - F(11, 10))
    v = f * z
    assert F(5, 4) < z < v < u and f < F(43, 25)
    assert z - F(7, 8) >= F(1, 8) and v - z >= F(1, 4)
    delta = r - F(7, 4) / (2 - s/(1-s)) * s
    M = 1/s - F(5, 4)
    kappa, b = F(7, 4) / (2 - s/(1-s)), (1-r)*s/(1-s)
    chord = kappa*s*(F(1, 4) - s/(1-s)) / (M-F(1, 4))
    A, B = F(5, 4)*delta + M*chord, delta - chord
    assert kappa == 7*(1-s)/(4*(2-3*s))
    assert chord == 7*s**2*(1-5*s)/(8*(2-3*s)**2)

    # A.1. At this point f*z=v; both hinges of F are accounted for.
    a0, a1 = (v+f*u-2*f)/2, (v-f*u)/2
    endpoints = [pos(((24-i)*a0+i*a1)/24) for i in range(25)]
    J = sum((a+b for a,b in zip(endpoints, endpoints[1:])), F(0)) / (16*24)
    base = ((f*u-v)/8 + (3*(v+f*u)**2 + pos(v+f*u-2*f)**2 -
             4*pos(v-f*u)**2)/(64*f) + J - (f*u**2 + v**2)/10)
    lam = f/8 + (3*(v+f*z)+pos(v+f*z-2*f))/32 - (v-z)/8 - f*z/5 + f/64
    P = (F("-.0427485")*(z-v) - F(".0013913") - F(".0031323")*(z-1)
         + F(".0454358")*pos(z-1) + F(".0159892")*pos(z-F(5,4))
         + F(".0069119")*pos(v-1) - F(".0543551")*pos(v-F(5,4)))

    def hinge(t):
        return pos(v-t+F(1,4))**2 - pos(v-t-F(1,4))**2

    Q = (F(".0168372") + F(".0120799")*(v-1) - F(".005266")*hinge(1)
         - F(".0013165")*hinge(F(5,4)) - F(".0070612")*hinge(F(3,2)))
    raw = (base-(lam+P)*(u-z) -(F(1,8)-v/80+Q)*(z-v)
           + (5*f/6144)/(1-5*B) + A*(f*u+v)/2+B*(f*u**2+v**2)/2)

    # A.2. Both alternatives use the same set of thirty-two panels.
    m = 3*f/4
    span = m*u
    start = 3*(v-f*u)/8
    differences = low = high = F(0)
    for i in range(32):
        left, right = F(i,32), F(i+1,32)
        dl, dh = pos(start+left*span), pos(start+right*span)
        al = max(F(0),left*span/4,m-4*(1-left)*span)
        ah = min(m,4*right*span,m-(1-right)*span/4)
        e, q = pos(al-dh), pos(dl-ah)
        differences += max(e,q)
        low += min(3*dl/4,5*e/4)
        high += min(3*al/4,5*q/4)
    normal = F(2,96)*u*differences
    shared = F(2,96)*u*min(low,high)
    L1 = (f*u+v)/2
    assert f < L1 and u < 2 and L1 > 0
    assert max(3*f/4, 3*(v+f*u)/8) == 3*L1/4
    assert 0 <= normal <= u*L1/2 < L1 and shared >= 0
    gain = normal*(1-kappa) + shared*kappa*b
    return raw-gain


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    derivative_bounds()
    for s, lo, hi in ((F(".198520"), F("5.84356e-5"), F("5.84357e-5")),
                      (F(".198528"), F("2.2488e-6"), F("2.2489e-6")),
                      (F(".198525"), F("2.3319e-5"), F("2.3320e-5")),
                      (F(".198528320"), F("1.33e-9"), F("1.34e-9")),
                      (F(".198528321"), F("-5.70e-9"), F("-5.68e-9"))):
        value = H(s)
        assert lo < value < hi
        print(f"s={s}: {lo} < H(627/500,849/500,8308377/5000000) < {hi}")
    print("Uniform derivative bounds and the signs bracketing the witness root: OK.")
