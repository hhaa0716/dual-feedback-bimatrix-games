"""Exact trajectory ledger for two-segment nonnegative-slope gates.
Usage: python check_steep_gate.py design.json
Required fields: s, mid, ending, cap and the 22 potential coefficients.
Additional fields: slope (default 4/5), gamma (required joint-tail curvature,
default 0), width (default 1/2), knots (default 1,5/4,3/2,7/4,2).
Every test uses exact rational arithmetic. This program verifies the transfer
hypotheses and error budget. The accompanying cube verifier checks negativity.
"""
import json
import sys
from fractions import Fraction as F
from math import factorial
from pathlib import Path


I_MIN, I_MAX = F(1, 4), F(4)
def potential_bounds(c, knots, width, B):
    """P basis: z-v,1,z-1; positive z-k,v-k; (v-z)+, min(1,4(v-z)+).
    Q basis: 1,v-1 and mollified hinges of half-width width/2 at the knots.
    Indices 3,4 and 17:22 belong to Q. All other indices belong to P.
    """
    assert len(c) == 22 and len(knots) == 5 and width > 0
    pz, pv = c[5:10], c[10:15]
    span = I_MAX - I_MIN
    MP = (span*abs(c[0])+abs(c[1])+3*abs(c[2])+span*abs(c[15])+abs(c[16])
          + sum((abs(a)+abs(b))*max(0, I_MAX-k) for a,b,k in zip(pz,pv,knots)))
    cross = abs(c[0])+abs(c[15])+4*abs(c[16])
    LP2 = cross+sum(map(abs, pv))
    LP = max(LP2, cross+abs(c[2])+sum(map(abs, pz)))
    smooth = c[17:]
    pos = lambda x: max(F(0), x)
    def hinge(v, k):
        return (pos(v-k+width/2)**2-pos(v-k-width/2)**2)/(2*width)
    def dq(v):
        return c[4]+sum(a*min(F(1), pos((v-k+width/2)/width)) for a,k in zip(smooth,knots))
    MQ = abs(c[3])+3*abs(c[4])+sum(abs(a)*hinge(I_MAX,k) for a,k in zip(smooth,knots))
    cuts = sorted({I_MIN,I_MAX} | {x for k in knots for x in (k-width/2,k+width/2) if I_MIN<x<I_MAX})
    LQ = max(abs(dq(v)) for v in cuts)
    # Phi_z'' is affine in each variable between consecutive spline knots.
    # Include both one-sided values at each endpoint.
    curvature = []
    for lo,hi in zip(cuts,cuts[1:]):
        mid = (lo+hi)/2
        ddq = sum(a/width for a,k in zip(smooth,knots) if abs(mid-k)<width/2)
        for v in (lo,hi):
            for z in (I_MIN,I_MAX):
                curvature.append(-2*(F(1,5)-B)+2*(-F(1,40)+2*dq(v))+(v-z)*2*ddq)
    return MP, LP, LP2, MQ, LQ, max(curvature)


def audit(design):
    r, s = F(1,5), F(design["s"])
    delta = r-s
    mid, ending, cap = map(F, (design["mid"], design["ending"], design["cap"]))
    slope = F(design.get("slope", "0.8"))
    assert F(7,8) <= mid <= I_MAX and slope >= 0 and ending >= 0
    # The gate's affine slopes before clipping are 0, slope, ending.
    D = max(F(1), slope, ending)
    # Per unit D, z*f costs 4+9/5, (z-2)*f costs another 2.
    zf=F(29,5)
    lambda_z=(F(1,8)+(3*zf+zf+2+4*zf)/32+F(1,8)+zf/5+F(38,128))
    lambda_y=F(3+1+4,32)+F(1,8)+F(9*4,5*128)
    assert lambda_z==F(5151,1600)<4 and lambda_y==F(69,160)<4
    assert 1 <= cap <= F(9,5)
    b = s*(1-r)/(1-s)
    scale = F(7,4)/(2-s/(1-s))
    B = r-scale*b
    A = B+(r-scale*s)/4
    assert B == 10*delta/(7+15*delta) and A == B+delta*(33+35*delta)/(16*(7+15*delta))
    assert 0 <= A <= F(1,4) and 0 <= B < r and 0 < scale <= 1
    assert b*(1-s)/(1-r) == s
    coefficients = list(map(F, design["coeffs"]))
    knots = list(map(F,design.get("knots", [1,"1.25","1.5","1.75",2])))
    width = F(design.get("width", ".5"))
    MP,LP,LP2,MQ,LQ,maxd2 = potential_bounds(coefficients, knots, width, B)
    gamma = F(design.get("gamma", "0"))
    assert gamma >= 0 and (not gamma or gamma>F(1,48))
    assert maxd2 <= -2*gamma, "The required curvature fails for the proposed tail potential."
    K, ell = 3*2**56, 20
    T0,T1 = F(1,2**30),F(1,64**ell)
    mu = F(1,2**24)
    # ln(3*2^56)<58 since ln(2)<1 and ln(3)<2, and 59/K < 2^-50.
    assert F(59,K) < F(1,2**50)
    base = 360*T0+450*D*T1+F(600+800*ell,K)+F(600,2**25)
    moment = 6*mu+(12*A+24*B)*(T0+D*T1)
    potentials = (16*MP+12*MQ)*T0+(48*LP+16*LQ)*T1+(180*LP2+48*MQ)*ell/K
    total = base+moment+potentials
    # The sparse reduction gives 6*scale*(5+1/4)*mu; use scale<=1.
    sparse = total+F(63,2)*mu
    assert total < sparse < F(1,40000)
    print("slope multiplier D", D, "joint curvature", gamma)
    print("s, b, scale, A, B:",s,b,scale,A,B)
    print("MP, LP, LP2, MQ, LQ:",MP,LP,LP2,MQ,LQ)
    print("maximum one-sided second derivative:",maxd2,float(maxd2))
    print("errors (full/sparse):",float(total),float(sparse))
    # A tighter elementary bound on the only nonrational term in the ledger.
    # Positive Taylor partial sums give ln(2)<0.7 and ln(3)<1.1.
    assert sum(F(7,10)**i/factorial(i) for i in range(4)) > 2
    assert sum(F(11,10)**i/factorial(i) for i in range(6)) > 3
    tighter_root = F(15,2**30)
    assert (1+F(11,10)+56*F(7,10))/K < tighter_root**2
    saving = 600*(F(1,2**25)-tighter_root)
    print("sharper logarithmic bounds (full/sparse):",float(total-saving),float(sparse-saving))
    return MP,LP,LP2,MQ,LQ,maxd2,total,sparse


if __name__ == "__main__":
    if len(sys.argv)!=2:
        raise SystemExit("usage: python check_steep_gate.py design.json")
    audit(json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"),parse_float=str))
