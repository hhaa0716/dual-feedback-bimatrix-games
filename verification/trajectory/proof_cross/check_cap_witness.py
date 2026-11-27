"""Enclose the final same-profile scalar certificate at a rational point.

Standard-library replay. The gate, potentials and variance partition are those
of proof198520. All arithmetic is rational, with integer-certified enclosures
for the only irrational operations (square roots). Both scalar estimates use
all thirty-two panels and all six feasible variance boxes.
"""
from fractions import Fraction as F
from math import isqrt


def pos(x):
    return max(F(0), x)


def root(x):
    assert isinstance(x, F) and x >= 0
    scale = 1 << 80
    i = isqrt((x.numerator * scale**2) // x.denominator)
    lo = F(i, scale)
    hi = lo if lo*lo == x else F(i+1, scale)
    assert lo*lo <= x <= hi*hi
    return lo, hi


def parameters(s, cut):
    low = s/(1-s)
    kappa = F(7, 4)/(2-low)
    b = F(4, 5)*low
    top = 1/s-F(5, 4)-cut
    deficit = F(1, 5)-kappa*s
    chord = kappa*s*(F(1, 4)-low)/(top-F(1, 4))
    return kappa, b, F(5, 4)*deficit+top*chord, deficit-chord


def time_ledger(A, B, long_clock=False):
    # Absolute and Lipschitz bounds for the exact P,Q coefficients.
    c = [F(x) for x in ('-.0427485','-.0013913','-.0031323','.0166372',
         '.0120799','.0454358','.0159892','0','0','0','.0069119','-.0543551',
         '0','0','0','0','0','-.005266','-.0013165','-.0070612','0','0')]
    knots = [F(i, 4) for i in range(4, 9)]
    p = F(15, 4)*abs(c[0])+abs(c[1])+3*abs(c[2])
    p += sum((abs(x)+abs(y))*(4-t) for x,y,t in zip(c[5:10],c[10:15],knots))
    lp2 = abs(c[0])+sum(map(abs,c[10:15]))
    lp = max(lp2,abs(c[0])+abs(c[2])+sum(map(abs,c[5:10])))
    q = abs(c[3])+3*abs(c[4])+sum(abs(x)*(4-t) for x,t in zip(c[17:],knots))
    def dq(v):
        return c[4]+sum(x*min(F(1),pos(2*(v-t+F(1,4)))) for x,t in zip(c[17:],knots))
    lq = max(abs(dq(v)) for v in [F(1,4),F(4),*[t+h for t in knots for h in (-F(1,4),F(1,4))]])
    K, H, T, mu, shift = 3*2**56, F(1,2**30), F(1,64**20), F(1,2**24), 15
    if long_clock:
        K, H, mu, shift = 3*2**72, F(1,2**36), F(1,2**30), 5
    return (6*mu+(360+600*shift)*H+450*T+F(16600,K)+(12*A+24*B)*(H+T)
            +(16*p+12*q)*H+(48*lp+16*lq)*T+(180*lp2+48*q)*20/K)


def panels(start, span, m, radius):
    mag = first = second = F(0)
    for i in range(32):
        l, h = F(i,32), F(i+1,32)
        left = max(F(0), span*l/4, m-4*span*(1-l))
        right = min(m, 4*span*h, m-span*(1-h)/4)
        if radius is not None:
            left, right = max(left,m*l-radius), min(right,m*h+radius)
        dl, dh = pos(start+l*span), pos(start+h*span)
        e, q = pos(left-dh), pos(dl-right)
        mag += max(e,q)
        first += min(3*dl/4,5*e/4)
        second += min(3*left/4,5*q/4)
    return mag, min(first,second)


def scalar(s, cut, point, long_clock=False):
    z,u,v = point
    f = min(F(43,25),1+pos(z-F(7,8))-F(7,20)*pos(z-F(11,10)))
    assert F(7,8)<z and F(1,4)<=v<=u<=4
    kappa,b,A,B = parameters(s,cut)
    x = v+f*u
    hz = v+f*z
    edges = [pos(((24-i)*(x-2*f)+i*(v-f*u))/48) for i in range(25)]
    trap = sum(a+b for a,b in zip(edges,edges[1:]))/(16*24)
    base = (f*u-v)/8+(3*x*x+pos(x-2*f)**2-4*pos(v-f*u)**2)/(64*f)
    base += trap-(f*u*u+v*v)/10
    # The tail variation term vanishes because v <= u.
    lam = f/8+(3*hz+pos(hz-2*f)+4*pos(v-f*z))/32-pos(v-z)/8-f*z/5
    lam += f*min(F(1),8*pos(z-F(7,8)))*(1+min(F(1),4*pos(v-z)))/128
    p = F('-.0427485')*(z-v)-F('.0013913')-F('.0031323')*(z-1)
    p += F('.0454358')*pos(z-1)+F('.0159892')*pos(z-F(5,4))
    p += F('.0069119')*pos(v-1)-F('.0543551')*pos(v-F(5,4))
    def spline(t):
        return pos(v-t+F(1,4))**2-pos(v-t-F(1,4))**2
    q = F('.0166372')+F('.0120799')*(v-1)
    q -= F('.005266')*spline(1)+F('.0013165')*spline(F(5,4))+F('.0070612')*spline(F(3,2))
    oldvar = 5*f/(6144*(1-5*B))
    raw = base-(lam+p)*(u-z)-(F(1,8)-v/80+q)*(z-v)+oldvar
    raw += (A*x+B*(f*u*u+v*v))/2

    m, H, start = 3*f/4, 9*f/8, 3*(v-f*u)/8
    span = m*u
    signed = abs(((start+span)**2-pos(start)**2)/(2*H)-f*u/4)
    penalty = 3*f*(F(1,5)-B)/4
    upper_var = F(2,3)*(u-F(1,4))*(4-u)
    cuts = [F(0),F(1,256),F(1,128),F(1,64),F(1,32),F(1,16)]
    m0, j0 = panels(start,span,m,None)
    fallback = u*((1-kappa)*m0+kappa*b*j0)/48
    bounds = []
    for i, a in enumerate(cuts):
        if a>upper_var:
            continue
        e = min(upper_var,cuts[i+1]) if i+1<len(cuts) else upper_var
        rms0,rms1 = root(penalty*a)
        ev0,ev1 = root(oldvar)
        r0,r1 = root(e/6)
        sigma0,sigma1 = root(e/32)
        # Increasing the radius weakens both panel gains. A larger subtracted
        # deviation also weakens the absolute-mass lower estimate.
        intervals = []
        for radius, sigma, rms, ev in ((r1,sigma1,rms0,ev1),(r0,sigma0,rms1,ev0)):
            mag, shared = panels(start,span,m,H*radius/u)
            gain = pos(rms-ev)**2 + (1-kappa)*max(u*mag/48,pos(signed-f*sigma))
            gain += kappa*b*u*shared/48
            intervals.append(gain)
        bounds.append(intervals)
    g_lo, g_hi = (max(fallback,min(x[j] for x in bounds)) for j in range(2))
    assert F(0)<=g_lo<=g_hi and g_hi-g_lo<F('1e-20')
    error = time_ledger(A,B,long_clock)
    return raw-g_hi,raw-g_lo,error


def main():
    point = tuple(map(F,('1.1285','1.1239','.9117')))
    # Exact decimal intervals for the fixed short-clock comparison, in units 1e-6.
    tests = [
        ('.1985185','0','.8773','.8774'),
        ('.1985185','.09','-2.2246','-2.2244'),
        ('.198518','0','2.5435','2.5436'),
        ('.198518','.09','-.55935','-.5593'),
        ('.1985175','0','4.2097','4.2098'),
        ('.1985175','.09','1.1058','1.1059'),
        ('.1985175','.15','-1.0551','-1.0550')
    ]
    for s,cut,lower,upper in tests:
        lo,hi,err = scalar(F(s),F(cut),point)
        assert F(lower) < 10**6*(lo+err) <= 10**6*(hi+err) < F(upper)
        print('short clock',s,cut,'scalar',float(lo),'scalar + error',float(hi+err))
    point = tuple(map(F,('1.1286','1.1241','.9118')))
    # These bounds are for the scalar itself, before adding any time error.
    tests = [('0','3.45791','3.45793'),('.09','.34775','.34777'),
             ('.15','-1.81751','-1.81749')]
    for cut,lower,upper in tests:
        lo,hi,err = scalar(F('.198515'),F(cut),point,True)
        assert lo==hi and F(lower)<10**6*lo<F(upper)
        assert F('5.46e-8')<err<F('5.463e-8')
        print('long clock, .198515',cut,'scalar',float(lo),'scalar + error',float(hi+err))
    for left,right,include_time in (('.09977936','.09977938',False),
                                    ('.10131030','.10131034',True)):
        left_lo,_,e_left = scalar(F('.198515'),F(left),point,True)
        _,right_hi,e_right = scalar(F('.198515'),F(right),point,True)
        if include_time:
            left_lo, right_hi = left_lo+e_left, right_hi+e_right
        assert left_lo>0>right_hi
    print('All stated point inequalities verified with rational endpoints.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use Python without -O to enable the exact assertions.')
    main()
