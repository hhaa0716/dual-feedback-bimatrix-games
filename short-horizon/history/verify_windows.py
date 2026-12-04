"""Exact history-window certificates for the nine-row orbit in Appendix N.

Uses only Python's standard library. An optional --game argument additionally
compares the physical table with a published JSON fixture.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path


S = F(3967, 20000)
D = 8


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mix(weights, rows):
    assert min(weights) >= 0 and sum(weights) == 1
    return [dot(weights, column) for column in zip(*rows, strict=True)]


def average(rows):
    return mix([F(1, len(rows))] * len(rows), rows)


def atom(j):
    return [F(i == j % D) for i in range(D)]


def rotate(v, t):
    return [v[(j-t) % D] for j in range(D)]


def game(v):
    return [rotate([F(x, 100) for x in v], i) for i in range(D)]


R = game([53, 0, 8, 33, 43, 85, 100, 99])
C = game([100, 100, 18, 0, 24, 0, 0, 45])
U = [F(1, D)] * D
SEED = [F(i, 255) for i in (128, 1, 2, 4, 8, 16, 32, 64)]
START = mix([F(1,4), F(3,4)], [U, SEED])
W = F(65171, 120200)
X = [rotate(START, t) for t in range(D)]
Q = [atom(t+1) for t in range(D)]
Y = [mix([W, 1-W], [atom(t), atom(t+4)]) for t in range(D)]


def gains(x, y):
    row = [dot(r, y) for r in R]
    col = mix(x, C)
    return max(row) - dot(x, row), max(col) - dot(y, col)


def mixed_deviation_gain(x, y, dev):
    pay = mix(x, C)
    return dot(pay, dev) - dot(pay, y)


def check_game(path):
    data = json.loads(path.read_text(encoding="utf8"))
    for name, ordinary in (("R", R), ("C", C)):
        physical = [[F(v) for v in row] for row in data[name]]
        assert physical == [mix(SEED, ordinary)] + ordinary


def calculate():
    report = {}
    def record(name, x, y):
        result = gains(x, y)
        assert max(result) <= S
        report[name] = dict(row_regret=str(result[0]), column_regret=str(result[1]))

    # For each historical primal Y[t], give a mixed column deviation which
    # improves by more than S against every x in conv(Q[0:3]).
    # Maximizing over pure deviations dominates every mixed deviation.
    devs = [average([atom(2), atom(3)]), atom(2), atom(2)]
    lower = [min(mixed_deviation_gain(q, y, dev) for q in Q[:3])
             for y, dev in zip(Y[:3], devs, strict=True)]
    assert min(lower) > S
    report["arbitrary_separate_weights_three_round_lower"] = list(map(str, lower))

    record("separate_four", average([Q[0], Q[3]]), average(Y[:2]))
    weights = [F(t, 10) for t in (3,2,1,4)]
    record("shared_four", mix(weights, Q[:4]), mix(weights, Y[:4]))

    # Fix the latest primal. At length four, even the optimal row weights fail.
    # Lengths 1--3 are covered by the previous, stronger lower bound.
    dev = average([atom(2), atom(3), atom(3), atom(4)])
    lower = min(mixed_deviation_gain(q, Y[3], dev) for q in Q[:4])
    assert lower > S
    report["latest_four_lower"] = str(lower)
    record("latest_five", average(Q[:5]), Y[4])

    equal = [gains(average(Q[:k]), average(Y[:k])) for k in range(1, D+1)]
    assert [max(g) <= S for g in equal] == [False]*4 + [True]*4
    assert equal[-1] == (0,0)
    report["uniform_q_y_max_by_length"] = [str(max(g)) for g in equal]

    # Fix the latest primal but also make the current center available.
    lower = []
    for k in (1,2,3):
        one = min(mixed_deviation_gain(q, Y[k-1], atom(k-1))
                  for q in Q[:k] + [X[k-1]])
        lower.append(one)
    assert min(lower) > S
    report["latest_with_current_center_lower_by_length"] = list(map(str, lower))
    record("latest_with_current_center_four",
           mix([F(1,5), F(1,5), F(3,5)], [Q[0], Q[3], X[3]]), Y[3])

    # Including past centers permits a second-round exit.
    record("latest_with_previous_center_two",
           mix([F(2,3), F(1,3)], [X[0], Q[1]]), Y[1])
    record("equal_centers_and_primals_two", average(X[:2]), average(Y[:2]))
    record("security_anchor_and_first_primal", U, Y[0])
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--game", type=Path)
    options = parser.parse_args()
    if options.game:
        check_game(options.game)
    print(json.dumps(calculate(), indent=2))
