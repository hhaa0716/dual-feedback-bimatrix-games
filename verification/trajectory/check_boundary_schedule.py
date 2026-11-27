"""Exact checks for the scale-aligned, endogenous best-column switch.

The published-bank result uses geometric-series and rounding bounds. The
small-bank run below instantiates the same native LP gates and grid updates
with explicitly declared laboratory filter parameters.
"""
from fractions import Fraction as F

def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),F(0))


def rounded(z,denom):
    scaled = [val*denom for val in z]
    a = [v.numerator//v.denominator for v in scaled]
    perm = sorted(range(len(z)),key=lambda i: (a[i]-scaled[i],i))
    for i in perm[:denom-sum(a)]:
        a[i] += 1
    return [F(k,denom) for k in a]


s = F(19853,100000)
delta = s/(1-s)
r = F(1,5)
b = (1-r)*delta
mu = F(1,2**24)
v = F(201,1000)
c0 = F(18,100)
Ybase = 1-delta


def matrices(eps):
    R = [(v,)*6, (1,1,F(3,1000),F(59,100),c0,c0),
         (1,1,F(3,1000),F(59,100),c0,c0), (1,1,1,1,c0,c0)]
    C = [(1,F(94,100),0,0,c0,F(12,100)), (Ybase-eps,0,1,0,Ybase-eps,0),
         (F(50,100),F(56,100),0,1,F(50,100),F(56,100)), (0,)*6]
    return R,C


def query_certificate(x,eps,initial):
    R,C = matrices(eps)
    q = 1 if initial else 2  # the specified deterministic optimal-row selection
    row = [dot(x,col) for col in zip(*R)]
    col = [dot(x,cj) for cj in zip(*C)]
    j = 0 if col[0]>=col[1] else 1
    assert col[j] == max(col) and col[j] > max(col[2:])
    G = [val-avg for val,avg in zip(R[q],row)]
    D = [col[j]-val for val in col]
    ell = 4+j
    a = (G[j]-G[ell])/D[ell]
    V = G[j]/(1+a)
    prob = (D[ell]-G[ell])/(D[ell]+G[j]-G[ell])
    assert a==1 and V==(1-v)*x[0]/2 and 0 < prob < 1
    y = [F(0)]*6
    y[j],y[ell] = prob,1-prob
    scores = [dot(row,y) for row in R]
    assert scores[1] == scores[2] == scores[3] > scores[0]
    assert V == scores[q]-dot(row,y) == dot(D,y)
    assert all(g+a*d >= G[j] for g,d in zip(G,D))
    if V > s:
        eta = 1-r if initial else F(1,2)
        for k in range(6):
            f1 = max(row[k] for row in R)-R[q][k]
            f2 = 1-C[q][k]
            assert (1-s)*max(f1,f2)+s*min(f1,f2) > s
            assert (1-eta)*(R[3][k]-R[q][k])+eta*f2 > b
    return j,a,V


def uniform_checks(eps):
    R,C = matrices(eps)
    assert min(R[0]) == v > max(row[4] for row in R[1:])
    assert max(C[3]) == 0 and s < v
    # All w through the first query at or above .510 satisfy w <= .511.
    maxw = F(511,1000)
    maxz = F(1,10**6)
    assert 1-2*maxz/(1-maxw)>1-F(3,1000)
    assert (1-F(3,2)*maxw)/(1-maxw)>1-F(59,100)
    assert (1-F(501,1000))*(1-v)/2 > s
    assert (1-F(510,1000))*(1-v)/2 < s
    # Lower bound on prob = 1-GH/(DL+GH-GL), where DL >= .82(1-w).
    assert 1-(1-v)/(2*(1-c0)) > F(1,2)
    for q,eta in ((1,1-r),(2,F(1,2))):
        for k in range(6):
            f1 = max(row[k] for row in R)-R[q][k]
            f2 = 1-C[q][k]
            assert (1-s)*max(f1,f2)+s*min(f1,f2)>s
            assert (1-eta)*(R[3][k]-R[q][k])+eta*f2>b


def kernel_bounds():
    K = 3*2**56
    m = 2*K//3
    assert K>=6000 and mu/41>F(1,2**30)
    # n_plus <= 2^38 * 64^(m-1), D > 64^(K-1).
    assert 6*(K-m) > 38 + 20 + K.bit_length()
    assert F(3,4)*(F(-2)+F(64,63))+F(1,10**6) < 0
    assert F(3,4)*(1-F(1,2)-F(1,63))-F(1,10**6)>F(1,3)
    assert F(3,4)*(1+F(65,4032))+F(1,10**6)<F(1,1)
    assert F(3,4)*mu/40*F(64,63)+F(1,10**6)/10 < F(1,10**6)
    assert F(12,100)/3>F(2,10**6)
    geometric = F(1+F(1,64),(1-F(1,64))**2)
    assert (2*128*F(9,16)+F(9*65,64))*geometric < 200
    # Whole normalized profile: N>K*n_plus, using b0+2 <= K/1000.
    assert 6*(K-m) > 38+20+2*K.bit_length()
    assert F(3,4)*(F(1,1000)-F(1,2*K))+F(1,10**6*K) < F(1,1000)
    assert 2+F(128,64*63)+F(65,63)+F(1,3)<4
    assert 30+6*(K-1)>200 and F(4,2**200)+2*(mu/40)<F(1,1000)
    # n = T gives Tp_K=2^30, hence (1-p_K)^T <= exp(-2^30)<1/4.
    assert F(3,4)*(1-F(1,4))-mu/100>F(51,100)


def literal(tiny_eps):
    # Compression for readable literal execution. Same payoff table, native
    # LP thresholds, source rounding; these time scales differ from the proof.
    K, rates, grid = 3,(F(1,256),F(1,1024),F(1,4096)),10**9
    e1 = (F(1),F(0),F(0),F(0))
    bank = [list(e1) for p in rates]
    previous = 0
    switch = None
    for n in range(4000):
        x = [val/4 + F(3,4*K)*sum(z[i] for z in bank) for i,val in enumerate(e1)]
        j,a,V = query_certificate(x,tiny_eps,n==0)
        assert j>=previous and (n or a==1)
        if j>previous:
            switch=n
        previous=j
        if V<=s:
            assert switch is not None and n>switch
            return switch,n
        q=1 if n==0 else 2
        bank=[rounded([(1-p)*z[k]+p*(k==q) for k in range(4)],grid) for z,p in zip(bank,rates)]
    raise AssertionError("unexpected nontermination in laboratory bank")


if __name__=="__main__":
    kernel_bounds()
    for eps in (F(1,10**4),F(1,10**8),F(1,2**120)):
        uniform_checks(eps)
        k,end=literal(eps)
        print("laboratory rounded filter:",eps,"H -> T at query",k,"first-LP exit at",end)
    print("Original-bank exact support, gate, switch-time and finite-score inequalities: OK")
