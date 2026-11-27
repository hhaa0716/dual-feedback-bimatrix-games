"""Exact local certificates for the payoff-profile family. Python 3, standard library.

No filter horizon is simulated. The large-horizon statement follows from the
uniform invariant in the accompanying proof. Tests of weighted LPs below check
primal and dual arrays against *all* pure actions of the constructed games.
"""
from fractions import Fraction as F
from itertools import product


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F(0))


def entries(s, eps):
    d = s / (1 - s)
    R = ((F(1, 2), F(2, 5), F(2, 5)), (1, 0, d), (1, 1, 0))
    C = ((1, 0, F(1, 10) + d), (1 - d - eps, 1, 0), (0, 0, 0))
    return R, C


def certificate(s, eps, w):
    reference = F(1, 5)
    cutoff = s * (1 - reference) / (1 - s)
    delta = s / (1 - s)
    row, col = entries(s, eps)
    x = (1-w, w, 0)
    xR, xC = ([dot(x, v) for v in zip(*matrix)] for matrix in (row, col))
    D = [max(xC) - a for a in xC]
    gain = [z - m for z, m in zip(row[1], xR)]
    # Equal dual scores at columns H and T, with H the unique best column.
    a = (gain[0] - gain[2]) / D[2]
    lam = a / (1 + a)
    V = (1 - lam) * gain[0]
    assert s < lam < 1-s and V > s
    assert max(xC) == xC[0] and D[1] > 0 and D[2] > 0
    dual = [(1-lam)*z + lam*d for z, d in zip(gain, D)]
    assert dual[0] == dual[2] == V < dual[1]
    # Primal mixture of T and H where row and column regret agree.
    t = (D[2] - gain[2]) / (gain[0] - gain[2] + D[2])
    y = (t, 0, 1-t)
    scores = [dot(v, y) - dot(xR, y) for v in row]
    col_regret = dot(D, y)
    assert 0 < t < 1 and scores[1] > max(scores[0], scores[2])
    assert scores[1] == col_regret == V
    assert all((1 - p)*z+p*col_regret <= V
               for z, p in product(scores, (s, 1-s)))
    # All three pure-column gates fail; the second LP has a strict lower
    # certificate at row 3, lambda=1-reference.
    for j in range(3):
        rloss = max(v[j] for v in row) - row[1][j]
        closs = max(col[1]) - col[1][j]
        pure_kite = (1-s)*max(rloss, closs)+s*min(rloss, closs)
        assert pure_kite > s
        assert reference*(row[2][j] - row[1][j]) + (1-reference)*closs > cutoff
    # Row 1 has value 2/5; testing T forces a unique row-security strategy.
    assert min(row[0]) == row[0][2] == F(2, 5) > max(row[1][2], row[2][2])
    assert col[2] == (0, 0, 0)
    # An anchored future query is a convex combination of these three vertices.
    for v in range(3):
        xz = [F(1, 4) * (i == 0) + F(3, 4)*(i == v) for i in range(3)]
        Z = [dot(xz, cj) for cj in zip(*col)]
        assert Z[0] > max(Z[1:])
    assert (row[1][0], col[1][0], row[1][2], col[1][2]) == (1, 1-delta-eps, delta, 0)
    assert (2-delta)/4 - F(1,4) == (1-delta)/4
    return V, a


def prefix_constants():
    K, J = 3*2**56, 3*2**51
    mu = F(1, 2**24)
    # n <= 64^J. All J fast branches contribute <=1 each; the geometric
    # sum of the remaining unrounded masses is < (64/63) h < 1.
    # Per-branch accumulated coordinate error n/D <= mu/300, since n<=T.
    bound = F(3, 4)*(F(J+1, K) + mu/300)
    assert J == K//32 and bound < F(1, 32)
    # Lower bound for the B dual slack after division by 1-w.
    d_min = F(9, 10)-F(1,4)
    c_b_min = 1-(1+F(1,4)+F(1,100))/32
    assert d_min*c_b_min/(d_min+F(1,320)) > F(9,10)
    assert F(31,128) > F(1,5)


if __name__ == "__main__":
    params = (F(4,21), F(19853,100000), F(199,1000))
    perturbations = (F(1,101), F(1,1000), F(1,10**6), F(1,10**12))
    weights = tuple(F(i, 32*16) for i in range(17))
    for s, eps, w in product(params, perturbations, weights):
        V, a = certificate(s, eps, w)
        if w == 0:
            assert V == F(1,4) and a == 1
    prefix_constants()
    print(f"{len(params)*len(perturbations)*len(weights)} exact primal/dual, exit,"
          " and future best-response checks passed; prefix inequalities passed.")
