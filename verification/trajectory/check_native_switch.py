"""Exact certificates for the three-query genuine column switch.

The small banks are literal rounded runs.  For the paper's bank we check
rational uniform bounds on its two updates; we do not expand its huge grid.
Only the Python standard library is needed.
"""

from fractions import Fraction as F


S = F(19853, 100000)
DELTA = S / (1 - S)
REF = F(1, 5)
MU = F(1, 2**24)


def game(theta):
    d = DELTA
    R = ((F(1, 2), F(1, 2), F(2, 5), F(2, 5)),
         (1-theta, 1, 0, d), (1, 1-theta, 0, d), (1, 1, 1, 0))
    C = ((1-4*theta, 1, 0, F(1, 10)+d),
         (1-d-theta, 0, 1, 0), (0, 1-d-theta, 1, 0), (0, 0, 0, 0))
    return R, C


def dot(a, b):
    return sum((v*w for v, w in zip(a, b)), F(0))


def check_query(x, theta, j, q):
    R, C = game(theta)
    xr = [dot(x, col) for col in zip(*R)]
    xc = [dot(x, col) for col in zip(*C)]
    assert all(xc[j] > xc[k] for k in range(4) if k != j)
    D = [xc[j] - entry for entry in xc]
    G = [F(payoff) - offset for payoff, offset in zip(R[q], xr)]
    a = (G[j] - G[3])/D[3]
    l = a/(1+a)
    V = (1-l)*G[j]
    assert S < l < 1-S and V > S
    dual_columns = [(1-l)*g + l*c for g, c in zip(G, D)]
    assert min(dual_columns) == dual_columns[j] == dual_columns[3] == V
    assert all(v > V for k, v in enumerate(dual_columns) if k not in (j, 3))
    t = (D[3]-G[3])/(D[3]+G[j]-G[3])
    y = [F(0)]*4
    y[j], y[3] = t, 1-t
    row_scores = [dot(row, y) for row in R]
    assert 0 < t < 1 and all(row_scores[q] > z for k,z in enumerate(row_scores) if k != q)
    assert row_scores[q] - dot(xr,y) == dot(D, y) == V
    # Strict row optimality at this optimal y gives the unique extracted q.
    for k in range(4):
        f1 = max(row[k] for row in R) - R[q][k]
        f2 = max(C[q]) - C[q][k]
        assert (1-S)*max(f1,f2) + S*min(f1,f2) > S
        assert REF*(R[3][k] - R[q][k]) + (1-REF)*f2 > S*(1-REF)/(1-S)
    return a


def rounded(z, denom):
    scaled = [v*denom for v in z]
    a = [w.numerator // w.denominator for w in scaled]
    order = sorted(range(len(a)), key=lambda i: (a[i]-scaled[i], i))
    for i in order[:denom-sum(a)]:
        a[i] += 1
    return [F(n,denom) for n in a]


def literal_replay(K, theta):
    horizon = 2**30 * 64**(K-1)
    T = int(40*horizon/MU)+1
    h = F(horizon,T)
    D = int(400*T/MU)
    move = [h/F(64)**i for i in range(K)]
    e1 = [F(1), F(0), F(0), F(0)]
    bank = [e1[:] for _ in move]
    for t,(j,q) in enumerate(((1,1),(0,2),(1,1))):
        x = [v/4 + F(3,4*K)*sum(z[i] for z in bank) for i,v in enumerate(e1)]
        a = check_query(x,theta,j,q)
        assert t or a == 1
        bank = [rounded([(1-p)*w+p*int(i == q) for i,w in enumerate(z)],D)
                for z,p in zip(bank,move)]


def original_parameter_inequalities():
    K = 3*2**56
    theta = F(1,2**120)  # all smaller positive perturbations also work
    min_h, max_h, invD = MU/41, MU/40, F(1,2**200)
    c = F(3,4*K)
    # S_horizon > 2^200, 40 S_horizon/MU < T < 41 S_horizon/MU.
    assert 30+6*(K-1) > 200 and K < 2**58
    assert max_h*2+4*invD < F(1,1000)
    Y = 1-DELTA-theta
    # One-step lower bound on x2-x3; two-step lower bound on x3-x2.
    assert Y*(c*min_h-2*invD) - 4*theta > 3*theta
    assert c*min_h**2 - 4*invD > 0
    assert 4*F(999,1000) > 3
    # Uniform LP bounds for all the three queries, where mass off e1 <= .001.
    gmin, gmax = F(499,1000), F(501,1000)
    lmin, lmax = DELTA-F(401,1000), DELTA-F(399,1000)
    dmin, dmax = F(898,1000)-DELTA, F(902,1000)-DELTA
    amin, amax = (gmin-lmax)/dmax, (gmax-lmin)/dmin
    assert F(99,100) < amin <= amax < F(101,100)
    assert S < amin/(1+amin) <= amax/(1+amax) < 1-S
    assert gmin/(1+amax) > S
    assert F(3,5) < (dmin-lmax)/(dmax+gmax-lmin)
    assert (dmax-lmin)/(dmin+gmin-lmax) < F(13,20)
    assert -F(401,1000)+amin*F(998,1000) > gmax
    assert 3*amin > F(1001,1000)
    assert (1-REF)*DELTA == S*(1-REF)/(1-S) < REF
    assert 1-REF-REF*DELTA > S*(1-REF)/(1-S)


if __name__ == "__main__":
    original_parameter_inequalities()
    count = 0
    for K in (6, 12, 24, 48, 96):
        for prec in (120, 150, 200):
            literal_replay(K, F(1,2**prec))
            count += 1
    print(f"{count} rounded three-query runs: unique columns T,H,T; unique feedback rows 2,3,2.")
    print("Original K=3*2^56 and original rounding: uniform rational inequalities passed.")
