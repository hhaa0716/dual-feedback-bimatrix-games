"""Exact finite replay for a rational instance of the translation construction."""
from fractions import Fraction as Q


def dot(left, right):
    return sum((x * y for x, y in zip(left, right)), Q(0))


def mix(x, y, weight):
    return x * (1 - weight) + y * weight


def weighted_regret(row, col, s):
    return (1 - s) * max(row, col) + s * min(row, col)


def verify(s=Q(39, 200), y=Q(303, 400), safety=Q(1951, 10000), epsilon=Q(1, 10**8)):
    r, rho = Q(1, 5), Q(1, 4)
    a = 1 - rho
    x, b = 1 - y, s * (1 - r) / (1 - s)
    rates = (Q(1, 8), Q(1, 12), Q(1, 18))
    count = len(rates)
    nsteps = 32
    f = lambda k: 1 - sum(((1 - p) ** k for p in rates), Q(0)) / count
    d = 1
    while f(d) < Q(2, 3):
        d += 1
    h = Q(2, 3)
    weight = (h - f(d - 1)) / (f(d) - f(d - 1))
    assert 1 < d < nsteps - 3
    g = rho * (x - safety) + a * y * h
    assert g > 2 * s and y > 3 * max(rates)

    # Rows: 0=initial, 1=security, v+2=feedback(v), last=second LP witness.
    # Columns: [0,nsteps) main, [nsteps,2*nsteps) private, then calibration and safety.
    nr, nc = nsteps + 3, 2 * nsteps + 2
    initial, security, aux = 0, 1, nr - 1
    remote, screen = nc - 2, nc - 1
    left = [[Q(0) for _ in range(nc)] for _ in range(nr)]
    right = [[Q(0) for _ in range(nc)] for _ in range(nr)]
    left[security] = [safety] * nc
    for j in range(nsteps):
        z = [max(Q(0), f(cut) - f(j)) / (1 - f(j)) for cut in (d - 1, d)]
        init_head = mix(z[0], z[1], weight)
        left[initial][j] = x + (1 - x) * init_head
        right[initial][j] = y * init_head
        right[security][j] = 1
        left[aux][j] = left[aux][nsteps + j] = 1
        for v in range(nsteps):
            lag = j - v
            indicator = mix(Q(lag <= d - 1), Q(lag <= d), weight)
            left[v + 2][j] = x + (1 - x) * indicator
            right[v + 2][j] = (y * indicator) if lag >= 1 else 0
            right[v + 2][nsteps + j] = Q(v == j)
    for i in range(nr):
        left[i][remote] = safety if i == security else x
    right[security][remote] = 1
    for j in range(nsteps):
        for i in [initial, aux, *range(2, nsteps + 2)]:
            left[i][j] = x + (1 - epsilon) * (left[i][j] - x)
        left[j + 2][j] = 1 - epsilon * a * h * (1 - x)
    assert all(left[i][screen] == 0 for i in range(nr) if i != security)
    assert all(c == 0 for c in right[aux])
    filters = [[Q(i == initial) for i in range(nr)] for _ in rates]
    rcols, ccols = list(zip(*left)), list(zip(*right))
    for v in range(nsteps):
        qrow = v + 2
        center = [rho * (i == security) + a * sum((z[i] for z in filters), Q(0)) / count
                  for i in range(nr)]
        assert sum(w > 0 for w in center) + 1 == qrow + 1  # one-based row
        pay_r = [dot(center, col) for col in rcols]
        pay_c = [dot(center, col) for col in ccols]
        br = max(pay_c)
        assert [j for j, c in enumerate(pay_c) if c == br] == [v]
        row_gain = [left[qrow][j] - pay_r[j] for j in range(nc)]
        col_gap = [br - c for c in pay_c]
        dual = [u + w for u, w in zip(row_gain, col_gap)]
        assert min(dual) == dual[remote] == dual[v] == g
        weight_main = (col_gap[remote] - row_gain[remote]) / (2 * col_gap[remote])
        row_payoff = [mix(t[remote], t[v], weight_main) for t in left]
        primal_r = max(row_payoff) - dot(center, row_payoff)
        primal_c = mix(col_gap[remote], col_gap[v], weight_main)
        assert row_payoff[qrow] == max(row_payoff)
        if epsilon > 0:
            assert all(row_payoff[qrow] > other for i, other in enumerate(row_payoff) if i != qrow)
        assert primal_r == primal_c == g / 2 > s
        max_at_q = max(right[qrow])
        for j in range(nc):
            row = max(rcols[j]) - left[qrow][j]
            col = max_at_q - right[qrow][j]
            assert weighted_regret(row, col, s) > s
            assert r * (left[aux][j] - left[qrow][j]) + (1 - r) * col > b
        for p, z in zip(rates, filters):
            z[:] = [mix(mass, Q(i == qrow), p) for i, mass in enumerate(z)]
    print(f'PASS {nr} rows, {nc} columns, {nsteps} exact LP certificates; epsilon={epsilon}')
    print(f'cutoffs {d-1}, {d}; interpolation {weight}; first LP value {g/2}; '
          f'reference threshold {b}; target {s}')


if __name__ == '__main__':
    verify(epsilon=Q(0))
    verify()
    for s_test in (Q(4, 21), Q("0.195262145875")):
        y_max = 1 - s_test / (1 - s_test)
        y_min = max(Q(1, 2), 9 * s_test - 1)
        assert y_min < y_max
        y_test = (y_min + y_max) / 2
        r_test = (s_test + min(1 - y_test, 1 + y_test - 8 * s_test)) / 2
        verify(s_test, y_test, r_test)
