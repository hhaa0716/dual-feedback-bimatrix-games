"""Direct rational audit of every original LP column on a small timing instance."""

from fractions import Fraction as Q
from math import lcm


def check_trial(steps, size, s, epsilon, screen_all_pure=False):
    rates = tuple(Q(1, value) for value in steps)
    r, a, rho = Q(1, 5), Q(3, 4), Q(1, 4)
    lam = 1 - s / (1 - s)
    assert Q(4, 21) <= s < Q(1, 5) and 2 - 12 * s + 9 * s * s > 0
    assert lam > Q(3, 4)
    Y = (max(Q(3, 4), 9 * s - 1) + lam) / 2
    r0 = (s + min(1 - Y, 1 + Y - 8 * s)) / 2
    x, H = 1 - Y, Q(2, 3)
    G = (1 + Y - r0) / 4
    b = (1 - r) * s / (1 - s)

    def F(time):
        if time < 0:
            return Q(0)
        return 1 - sum((1 - rate) ** time for rate in rates) / len(rates)

    cutoff = 1
    while F(cutoff) < H:
        cutoff += 1
    theta = (H - F(cutoff - 1)) / (F(cutoff) - F(cutoff - 1))
    assert cutoff < size and 0 < theta <= 1
    weights = [(cutoff - 1, 1 - theta), (cutoff, theta)]

    # Rows I,A,U_0,...,U_{N-1},P, then six W rows and a representative
    # copy of W_1 for padding (or one zero row for the original table).
    # Columns in order J_0,...,J_{N-1},L,B_0,...,B_{N-1},O.
    anchor, witness = 1, size + 2
    cal = size
    row_count, col_count = size + (10 if screen_all_pure else 4), 2 * size + 2
    R = [[Q(0)] * col_count for _ in range(row_count)]
    C = [[Q(0)] * col_count for _ in range(row_count)]
    R[anchor] = [r0] * col_count
    for t in range(size):
        z = sum(w * max(0, F(d) - F(t)) / (1 - F(t)) for d, w in weights)
        R[0][t] = x + (1 - epsilon) * (1 - x) * z
        C[0][t] = Y * z
        C[anchor][t] = 1
        R[witness][t] = x + (1 - epsilon) * (1 - x)
        R[witness][cal + 1 + t] = 1
        for v in range(size):
            high = sum(w for d, w in weights if t - v <= d)
            recent = sum(w for d, w in weights if 1 <= t - v <= d)
            R[2 + v][t] = x + (1 - epsilon) * (1 - x) * high
            C[2 + v][t] = Y * recent
        R[2 + t][t] = 1 - epsilon * a * H * (1 - x)
        C[2 + t][cal + 1 + t] = 1
        R[2 + t][cal] = x
    R[0][cal] = R[witness][cal] = x
    C[anchor][cal] = 1
    if screen_all_pure:
        C[witness][cal] = 1
        for i in range(6):
            R[witness + 1 + i][cal] = 1
            C[witness + 1 + i][cal + 1 + i] = 1
        R[-1], C[-1] = R[witness + 1].copy(), C[witness + 1].copy()
        W = C[witness + 1:witness + 7]
        assert max(sum(row[j] for row in W) / 6 for j in range(col_count)) <= Q(1, 6) < s
    else:
        assert min(max(line) for line in C) == 0
    assert all(0 <= y <= 1 for matrix in (R, C) for row in matrix for y in row)
    assert min(R[anchor]) == r0
    assert R[anchor][-1] == r0 and all(line[-1] == 0 for i, line in enumerate(R) if i != anchor)
    max_R = [max(r[j] for r in R) for j in range(col_count)]
    if screen_all_pure:
        for i in range(row_count):
            best_C = max(C[i])
            for j in range(col_count):
                f1, f2 = max_R[j] - R[i][j], best_C - C[i][j]
                assert (1 - s) * max(f1, f2) + s * min(f1, f2) > s
    branch_masses = [[Q(1)] + [Q(0)] * (row_count - 1) for _ in rates]
    required_grid = 1
    for v in range(size):
        q = 2 + v
        cen = [a * sum(branch[i] for branch in branch_masses) / len(rates)
               for i in range(row_count)]
        cen[anchor] += rho
        assert sum(cen) == 1 and sum(y > 0 for y in cen) == v + 2

        def at_center(matrix):
            return [sum(weight * matrix[i][j] for i, weight in enumerate(cen) if weight)
                    for j in range(col_count)]

        cen_R, cen_C = at_center(R), at_center(C)
        best = max(cen_C)
        assert [j for j, y in enumerate(cen_C) if y == best] == [v]
        q_values = [R[q][j] - cen_R[j] for j in range(col_count)]
        d_values = [best - y for y in cen_C]
        scores = [z + d for z, d in zip(q_values, d_values)]
        assert scores[v] == scores[cal] == G and min(scores) == G and G / 2 > s
        prob = (G / 2 - q_values[cal]) / (q_values[v] - q_values[cal])
        assert 0 < prob < 1
        gains = [prob * (row[v] - cen_R[v]) + (1 - prob) * (row[cal] - cen_R[cal]) for row in R]
        assert max(gains) == G / 2 and [k for k, value in enumerate(gains) if value == G / 2] == [q]
        assert prob * d_values[v] + (1 - prob) * d_values[cal] == G / 2
        for j in range(col_count):
            f1, f2 = max_R[j] - R[q][j], 1 - C[q][j]
            assert (1 - s) * max(f1, f2) + s * min(f1, f2) > s
            assert r * (R[witness][j] - R[q][j]) + (1 - r) * f2 > b
        for rate, masses in zip(rates, branch_masses):
            for i in range(v + 3):
                masses[i] = (1 - rate) * masses[i] + rate * (i == q)
                required_grid = lcm(required_grid, masses[i].denominator)
    print(f"screen_all_pure={screen_all_pure}, s={s}, steps={steps}, rounds={size}, cutoff={cutoff}, theta={theta}, "
          f"epsilon={epsilon}, grid multiple has {required_grid.bit_length()} bits: PASS")


if __name__ == "__main__":
    check_trial((8, 16, 24), 32, Q(39, 200), Q(1, 100000))
    check_trial((6, 21), 28, Q(39, 200), Q(1, 1000000))
    check_trial((8, 16, 24), 32, Q(39, 200), Q(1, 100000), screen_all_pure=True)
    check_trial((6, 21), 28, Q(39, 200), Q(1, 1000000), screen_all_pure=True)
    check_trial((8, 16, 24), 32, Q(4, 21), Q(1, 100000), screen_all_pure=True)
    check_trial((6, 21), 28, Q(195262145, 10**9), Q(1, 10**14), screen_all_pure=True)
