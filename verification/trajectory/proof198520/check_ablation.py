"""Exact ablation of joint head variance and support at a fixed rational point."""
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


def root_bounds(x):
    """Dyadic bounds certified by integer squaring, including x=0."""
    from math import isqrt
    assert x >= 0
    k = 1 << 65
    lo = F(isqrt((x.numerator*k*k)//x.denominator), k)
    hi = lo if lo*lo == x else lo + F(1,k)
    assert lo*lo <= x <= hi*hi
    return lo, hi


def joint_gain_lower():
    s = F(4963,25000)
    z,u,v = map(F,('1.51','1.53','1.38'))
    f = 1+(z-F(7,8))-F(7,20)*(z-F(11,10))
    m, start, H = 3*f/4, 3*(v-f*u)/8, 9*f/8
    span = m*u
    theta = F(1,2)
    scale = F(7,4)/(2-s/(1-s))
    b = F(4,5)*s/(1-s)
    beta = F(397480624571,246556464200000)
    variance_ub = 5*f*(1-theta)**2/(1536*(1-5*beta))
    ph = 3*f*(F(1,5)-beta)/4
    cap = F(2,3)*(u-F(1,4))*(4-u)
    zabs = abs(((start+span)**2-positive(start)**2)/(2*H)-f*u/4)
    cuts=[F(0),F(1,256),F(1,128),F(1,64),F(1,32),F(1,16)]
    values=[]
    for k, low_var in enumerate(cuts):
        if low_var>cap: continue
        high_var=min(cap,cuts[k+1]) if k+1<len(cuts) else cap
        radius=H*root_bounds(high_var/6)[1]/u
        penalty=positive(root_bounds(ph*low_var)[0]-root_bounds(variance_ub)[1])**2
        normal=left=right=F(0)
        for j in range(32):
            l,h=F(j,32),F(j+1,32)
            al=max(F(0),span*l/4,m-4*(1-l)*span,m*l-radius)
            ar=min(m,4*h*span,m-(1-h)*span/4,m*h+radius)
            tl=positive(start+l*span); tr=positive(start+h*span)
            p,q=positive(al-tr),positive(tl-ar)
            normal+=max(p,q)
            left+=min(3*tl/4,5*p/4)
            right+=min(3*al/4,5*q/4)
        abs_lower=max(u*normal/48,positive(zabs-f*root_bounds(high_var/32)[1]))
        gain=penalty+(1-scale)*abs_lower+scale*b*u*min(left,right)/48
        values.append(gain)
    return min(values)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to retain exact verification assertions.')
    raw,_,uncoupled,err=evaluate()
    coupled_upper=raw-joint_gain_lower()
    assert uncoupled+err>0 and coupled_upper+err<0
    print('Same target, gate, potentials and time budget; only the head estimate differs.')
    print('Without joint head estimate, rational value plus error:',uncoupled+err,'=',float(uncoupled+err))
    print('With joint head estimate, rational upper bound plus error:',float(coupled_upper+err))


