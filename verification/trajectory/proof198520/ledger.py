"""Exact rational transfer ledger for the full-information theorem."""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
import json
import re
HERE = Path(__file__).resolve().parent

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


def moments(s,native):
    if native:
        lo=s/(1-s)
        scale=F(7,4)/(2-lo)
        delta0=F(1,5)-scale*s
        clipping=s*(F(1,4)-lo)
        upper=(1/s-F(5,4)) if native=='short' else F(4)
        chord=scale*clipping/(upper-F(1,4))
        return F(5,4)*delta0+upper*chord, delta0-chord
    d=F(1,5)-s
    B=10*d/(7+15*d)
    return B+d*(33+35*d)/(16*(7+15*d)), B

def native_ledger(design,native=True):
    A,B=moments(F(design['s']),native)
    assert 0<A<F(1,4) and 0<B<F(1,5)
    p,lp,lp2,q,lq,d2=potential_bounds(list(map(F,design['coeffs'])),[F(i,4) for i in range(4,9)],F(1,2),B)
    K=3*2**56; H=F(1,2**30); T=F(1,64**20); mu=F(1,2**24)
    total=6*mu+360*H+450*T+F(16600,K)+600*15*H+(12*A+24*B)*(H+T)+(16*p+12*q)*H+(48*lp+16*lq)*T+(180*lp2+48*q)*20/K
    return d2,total


def independent_curvature(design, native):
    _,B=moments(F(design['s']),native)
    coeff=list(map(F,design['coeffs']))
    knots=[F(i,4) for i in range(4,9)]
    cuts=sorted({F(1,4),F(4)}|{v+k for v in knots for k in (F(-1,4),F(1,4))})
    max_second=-10
    for l,r in zip(cuts,cuts[1:]):
        for t in (l,r):
            for z in (F(1,4),F(4)):
                dq=coeff[4]
                ddq=0
                for weight,knot in zip(coeff[17:],knots):
                    lo,hi=knot-F(1,4),knot+F(1,4)
                    dq+=weight*min(1,max(0,2*(t-lo)))
                    if lo < (l+r)/2 < hi:
                        ddq+=2*weight
                second=-2*(F(1,5)-B)-F(1,20)+4*dq+2*(t-z)*ddq
                max_second=max(max_second,second)
    if max_second > -2*F(design['gamma']):
        raise ValueError(f'Curvature {max_second} fails')
    return max_second


INPUT_HASHES = {'design.json': 'de6158872359d948bc3e8281d1f769be63aee37c3d2f952110234e0c08b40488', 'cube.cpp': 'ab4ad025e9e49d0b0c361bc8666740c384dba0dca50c8d43e86223bc1efd6a94', 'binary.cpp': 'f8f5ce6bee1df3fbc897b6e8ce7cf25d1f6a8006e74780961e3ee3dd220abfcd', 'binary.cfg': '6d2a10717641f1f4a72cca6e46cd121a3f68b6b4841f573841baf9de6c1a3f29'}
NATIVE = 'short'

def verify():
    for name, expected in INPUT_HASHES.items():
        assert sha256((HERE / name).read_bytes()).hexdigest() == expected, name
    with (HERE / 'design.json').open(encoding='utf8') as fp:
        design = json.load(fp)
    s = F(design['s'])
    assert F(4,21) <= s < F(1,5) and (1/s-F(5,4)) <= 4
    A, B = moments(s,NATIVE)
    kappa=F(7,4)/(2-s/(1-s))
    D=F(1,5)-kappa*s
    M=1/s-F(5,4) if NATIVE=='short' else F(4)
    assert M>F(1,4) and A+B*M == D*(F(5,4)+M)
    assert A+B/4 == F(3,2)*D+kappa*s*(F(1,4)-s/(1-s))
    slope,mid,ending,cap,gamma=[F(design[k]) for k in ('slope','mid','ending','cap','gamma')]
    assert 0<=slope<=1 and 0<=ending<=1 and F(7,8)<mid<=4 and 1<=cap<=F(9,5) and gamma>F(1,48)
    coefficients = list(map(F,design['coeffs']))
    config = [F(*map(int,line.split())) for line in (HERE/'binary.cfg').read_text().splitlines()]
    assert config == [F(1,5)-s,-F(1,100000),slope,mid,ending,cap,F(1,2),gamma,*coefficients]
    source = (HERE/'cube.cpp').read_text(encoding='utf8')
    def rational(name):
        value = re.search(name+r'\s*=\s*c\((-?\d+),(\d+)\)',source)
        assert value, name
        return F(int(value[1]),int(value[2]))
    assert rational('qa') == A and rational('qb') == B
    weights = list(map(lambda pair: F(int(pair[0]),int(pair[1])), re.findall(r'(?:lam=lam|tail_multiplier=tail_multiplier)\+c\((-?\d+),(\d+)\)\*',source)))
    ordered=[0,1,2,*range(5,17),3,4,*range(17,22)]
    assert weights == [coefficients[i] for i in ordered if coefficients[i]]
    assert sum(F(7,10)**i / factorial(i) for i in range(4)) > 2
    assert sum(F(11,10)**i / factorial(i) for i in range(6)) > 3
    assert (1+F(11,10)+56*F(7,10))/(3*2**56) < F(15,2**30)**2
    curvature,total = native_ledger(design,NATIVE)
    assert curvature == independent_curvature(design,NATIVE)
    assert curvature <= -2*F(design['gamma']) and total < F(1,100000)
    print('s',s,'A',A,'B',B)
    print('max curvature',curvature,'error upper bound',total,'=',float(total))

if __name__ == '__main__':
    verify()
