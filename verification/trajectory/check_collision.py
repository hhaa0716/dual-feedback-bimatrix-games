"""Best-column collision bound using exact rational convolutions.

Compare circular labels and zero extension on deterministic finite windows.
The tests are of the theorem about observations, not an LP-trajectory search.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def cumulative_heads(u):
    u = min(u, F(2, 3))
    return 4 * (3*u/4 - 9*u*u/16)


def cumulative_tails(u):
    if u <= F(2, 3):
        return F(0)
    return 1 / (1 - 3*u/4) - 3*u


def mixture(n, rates, cumulative):
    k = len(rates)
    coefficients = [cumulative(F(i+1,k)) - cumulative(F(i,k)) for i in range(k)]
    assert sum(coefficients) == 1 and min(coefficients) >= 0
    periodic = [F(0) for _ in range(n)]
    plain = [F(0) for _ in range(n)]
    boundary = F(0)
    mean = F(0)
    for w, p in zip(coefficients, rates):
        if w:
            missing = (1-p)**n
            weights = [p*(1-p)**(d-1) for d in range(1,n+1)]
            for d, z in enumerate(weights):
                plain[d] += w*z
                periodic[d] += w*z/(1-missing)
            mean += w/p
            boundary += w*(1-missing)/(n*p)
    assert sum(periodic) == 1
    assert boundary == 1 - sum(sum(plain[:n-1-v]) for v in range(n))/n
    assert 0 < boundary <= min(1,mean/n)
    return periodic, plain, boundary


def check_labels(labels, p, q):
    n = len(labels)
    actual = F(0)
    lower = F(0)
    for j in set(labels):
        f = [int(x==j) for x in labels]
        match = F(0)
        for v in range(n):
            first = sum(p[d]*f[(v+d+1)%n] for d in range(n))
            second = sum(q[d]*f[(v+d+1)%n] for d in range(n))
            match += first*second/n
        freq2 = F(sum(f),n)**2
        assert match >= freq2
        actual += match
        lower += freq2
    return lower, actual


def finite_game(rng, n):
    # Distinct rows q use concrete columns of one fixed pair of payoff tables.
    labels = [rng.randrange(4) for _ in range(n)]
    q_rows = [rng.randrange(3) for _ in range(n)]
    s = F(19853, 100000)
    ell = 1-s/(1-s)
    # Columns (0,1) and (2,3) are close in C, without being identical.
    C, R = [], []
    for _ in range(3):
        prototypes = [F(rng.randrange(12), 13) for _ in range(2)]
        row = [prototypes[j//2] + F(rng.randrange(2), 130) for j in range(4)]
        C.append(row)
        R.append([min(1, 1+ell-y) * F(rng.randrange(10,15),14) for y in row])
    for x,y in zip(R,C):
        assert all(a+b <= 1+ell for a,b in zip(x,y))
    k = 6
    rates = [F(1,2*64**i) for i in range(k)]
    pc, p, _ = mixture(n,rates,cumulative_heads)
    qc, q, boundary = mixture(n,rates,cumulative_tails)
    assert boundary <= F(64,7*k*n)/rates[-1]
    freq2,_ = check_labels(labels,pc,qc)
    clustered,_ = check_labels([j//2 for j in labels],pc,qc)
    finite = periodic = F(0)
    for v,row in enumerate(q_rows):
        pf = [sum(pc[d] for d in range(n) if labels[(v+d+1)%n] == j) for j in range(4)]
        qt = [sum(qc[d] for d in range(n) if labels[(v+d+1)%n] == j) for j in range(4)]
        overlap = sum(min(u,w) for u,w in zip(pf,qt))
        assert overlap >= sum(u*w for u,w in zip(pf,qt))
        assert overlap >= sum(min(u,w) for u,w in zip(pc,qc))
        vertices = [(0,0),(1,0),(1,ell),(ell,1),(0,1)]
        exact = sum(max(u*(x+y)-w*y for x,y in vertices) for u,w in zip(pf,qt))
        assert exact == 1+ell-ell*overlap
        for d in range(n):
            j = labels[(v+d+1)%n]
            H,Y = R[row][j]+C[row][j],C[row][j]
            periodic += (pc[d]*H - qc[d]*Y)/(4*n)
            if v+d+1 < n:
                finite += (p[d]*H - q[d]*Y)/(4*n)
    assert finite <= periodic + boundary/4
    assert periodic <= (1+ell-ell*freq2)/4
    assert periodic <= (1+ell-(ell-F(1,130))*clustered)/4


if __name__ == "__main__":
    total = 0
    rng = Random(41)
    for n in range(1,7):
        rates = [F(3,4*4**i) for i in range(6)]
        p, _, _ = mixture(n,rates,cumulative_heads)
        q, _, _ = mixture(n,rates,cumulative_tails)
        for alphabet in ((2,3) if n<=4 else (2,)):
            for labels in product(range(alphabet),repeat=n):
                check_labels(labels,p,q)
                total += 1
    for t in range(18):
        finite_game(rng,4+t%7)
    print(total, "periodic label sequences and 18 finite two-matrix tables checked exactly.")
