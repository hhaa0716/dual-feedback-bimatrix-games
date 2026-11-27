"""Audit the archived FIS pairings and exact certificates using only Python's standard library.

Run python audit_paired.py from the unpacked experiment, next to its results/ folder.
This checks recorded timings and solver controls without running or timing an LP.
"""
import csv
import io
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parent
TARGET = Fraction(19853, 100000)
# TS, without reference LP, with reference LP, incremental ms (paper precision).
TABLE = {
    "fis_a": ("0.338514", "0.135605", "0.135605", "0.00"),
    "fis_b": ("0.318913", "0.318913", "0.115460", "1.48"),
    "fis_c": ("0.325432", "0.325432", "0.156401", "1.54"),
    "fis_d": ("0.325344", "0.325344", "0.156401", "1.60"),
}


def read_csv(name):
    return list(csv.DictReader(io.StringIO((ROOT / name).read_text(encoding="utf-8-sig"))))


def read_json(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8-sig"))


def payoff(raw):
    assert len(raw) == 5 and all(len(row) == 5 for row in raw)
    assert all(type(a) is int for row in raw for a in row)
    lo, hi = min(map(min, raw)), max(map(max, raw))
    assert lo < hi
    return [[Fraction(a - lo, hi - lo) for a in row] for row in raw]


def dot(a, b):
    assert len(a) == len(b)
    return sum(u * v for u, v in zip(a, b))


def deviation_scores(R, C, x):
    """Linear payoffs against each pure column for the row deviations and column regret."""
    base_r = [dot(x, col) for col in zip(*R)]
    base_c = [dot(x, col) for col in zip(*C)]
    rows = [[a - b for a, b in zip(row, base_r)] for row in R]
    return rows + [[max(base_c) - a for a in base_c]]


def audit_binary_example():
    R = ((0, 0), (1, 0), (0, 1))
    C = ((0, 0), (0, 1), (1, 0))
    h, d = Fraction(1, 2), Fraction(1, 3)
    x = (Fraction(3, 4), Fraction(1, 8), Fraction(1, 8))
    q = (0, h, h)
    # Against the uniform column no row can guarantee more than 1/2. The
    # security constraints q2,q3 >= 1/2 force the displayed row mixture.
    assert max(dot(row, (h, h)) for row in R) == min(dot(q, c) for c in zip(*R)) == h
    assert C[0] == (0, 0) and min(map(min, C)) == 0
    assert x == tuple(Fraction(3, 4) * int(i == 0) + Fraction(1, 4) * z for i, z in enumerate(q))
    # At x, the column has zero regret for every mixture, and the three
    # linear row scores are (0, t, 1-t) minus 1/8. The dual thus maximizes
    # (1-lambda)(min(q2,q3)-1/8). Both endpoints of each score are exact.
    base = Fraction(1, 8)
    assert deviation_scores(R, C, x) == [
        [-base, -base], [1 - base, -base], [-base, 1 - base], [0, 0]]
    # At q, either pure column has regrets (1/2,0); the uniform mixture has (0,0).
    scores = deviation_scores(R, C, q)
    assert [max(col) for col in zip(*scores[:-1])] == [h, h] and scores[-1] == [0, 0]
    assert max(dot(row, (h, h)) for row in scores) == 0
    endpoint = Fraction(1, 5)
    assert (1 - endpoint) * (h - base) > endpoint and (1 - endpoint) * h > endpoint

    # For each fixed pure row, give an optimal y and a dual mixture of two
    # deviation scores which yields the same lower bound on both pure columns.
    cases = (
        ((1, 0, 0), (h, h), 1, 2, h, h),
        ((0, 1, 0), (d, 1 - d), 2, 3, d, d),
        ((0, 0, 1), (1 - d, d), 1, 3, d, d),
    )
    for row, y, first, second, weight, value in cases:
        scores = deviation_scores(R, C, row)
        assert max(dot(score, y) for score in scores) == value
        assert all(weight * a + (1 - weight) * b == value
                   for a, b in zip(scores[first], scores[second]))


def audit_first_row(game, printed):
    """Certify the ordinary minimax-regret LP with the row fixed to e1."""
    # For a column mixture y, the maximum of these six row scores is its regret.
    scores = deviation_scores(payoff(game["R"]), payoff(game["C"]), (1, 0, 0, 0, 0))
    # Active constraints in all four LPs: deviation to row 2, and column regret.
    # The two active columns are 1 and 2. Solve the primal and dual indifference
    # equations on that 2-by-2 submatrix, then check every original constraint.
    row_deviation, col_regret = scores[1], scores[-1]
    a, b = row_deviation[:2]
    c, d = col_regret[:2]
    determinant = a - b - c + d
    y_first = (d - b) / determinant
    weight = (d - c) / determinant
    assert 0 <= y_first <= 1 and 0 <= weight <= 1
    upper = max(y_first * s[0] + (1 - y_first) * s[1] for s in scores)
    lower = min(weight * u + (1 - weight) * v for u, v in zip(row_deviation, col_regret))
    assert lower == upper < TARGET
    assert f"{float(upper):.6f}" == printed


def exact_certificate(game, cert, returned):
    R, C = payoff(game["R"]), payoff(game["C"])
    x, y = ([Fraction(w) for w in cert[key]] for key in ("x", "y"))
    for strategy, key in ((x, "x"), (y, "y")):
        assert len(strategy) == 5 and min(strategy) >= 0 and sum(strategy) == 1
        weights = [round(w * 10**10) for w in returned[key]]
        assert strategy == [Fraction(w, sum(weights)) for w in weights]
    row = [dot(values, y) for values in R]
    col = [dot(x, values) for values in zip(*C)]
    losses = max(row) - dot(x, row), max(col) - dot(col, y)
    assert losses == (Fraction(cert["row_regret"]), Fraction(cert["column_regret"]))
    assert max(losses) < TARGET
    return max(losses)


def audit_games():
    raw = read_json("source_fis/games_raw.json")
    base = "results/fis_ts001/"
    scores = read_csv(base + "paired.csv")
    assert len(scores) == 4 and {r["game"] for r in scores} == set(TABLE)
    sanity = {r["game"]: r for r in read_csv(base + "sanity.csv")}
    runs = {r["game"]: r for r in read_json(base + "strategies.json")}
    certs = read_json(base + "rational_certificates.json")
    native = read_json("results/first_round_public.json")
    first_row_values = dict(zip(("fis_a", "fis_b", "fis_c", "fis_d"),
                                ("0.151822", "0.115460", "0.104392", "0.104392")))
    for record in scores:
        name = record["game"]
        audit_first_row(raw[name], first_row_values[name])
        before, without, after, ms = (float(record[key]) for key in
            ("base_eps", "paper_before_eps", "paper_after_eps", "paper_extra_ms"))
        assert (f"{before:.6f}", f"{without:.6f}", f"{after:.6f}", f"{ms:.2f}") == TABLE[name]
        assert record["baseline"] == "TS_delta_0.001" and record["start"] == "glibc_1"
        assert native[name]["stage"] == "primary" and max(native[name]["oriented_regrets"]) < TARGET
        run = runs[name]
        exact = exact_certificate(raw[name], certs[name], run["paper_after"])
        assert abs(float(exact) - after) < 1e-9
        if name == "fis_a":
            assert record["paper_before_stage"] == "first_lp" and record["paper_called"] == "0"
            assert without == after and ms == 0
        else:
            assert record["paper_before_stage"] == "need_second" and record["paper_success"] == "1"
            assert record["paper_called"] == "1" and record["direct_success"] == "0"
            assert before == without == float(record["direct_eps"]) and ms > 0
            assert run["before"] == run["paper_before"] == run["direct"]
            feedback_row = 0 if name == "fis_b" else 3
            assert run["primary_feedback"] == [int(i == feedback_row) for i in range(5)]
            assert all(abs(a-b) < 1e-10 for a,b in zip(run["primary_feedback"], run["paper_after"]["x"]))
            assert float(sanity[name]["best_raw_prestage_or_TS_eps"]) > TARGET
            assert abs(float(sanity[name]["ordinary_minimax_at_q_eps"]) - after) < 1e-9
        if name == "fis_b":
            assert f"{without - after:.6f}" == "0.203452"
    changes = [(key, i, j) for key in ("R", "C") for i in range(5) for j in range(5)
               if raw["fis_c"][key][i][j] != raw["fis_d"][key][i][j]]
    assert changes == [("R", 2, 4)]


def audit_controls():
    other = [r for r in read_csv("results/fis_starts/paired.csv") if r["start"] != "glibc_1"]
    starts = [f"glibc_{s}" for s in range(2, 9)] + ["uniform"]
    assert len(other) == 32
    assert {(r["game"], r["start"]) for r in other} == {(g,s) for g in TABLE for s in starts}
    assert all(r["paper_before_stage"] == "baseline_already_passed" and float(r["base_eps"]) < TARGET for r in other)
    groups = {f"{dist}_{size}" for dist in ("binary", "grid") for size in ("3x2", "4x4", "8x8")}
    rows = [r for r in read_csv("original_control/instances.csv") if r["group"] in groups]
    assert len(rows) == 480 and {(r["group"], int(r["instance"])) for r in rows} == {
        (group, i) for group in groups for i in range(80)}
    summary = read_json("original_control/results.json")["groups"]
    for group in groups:
        assert Counter(r["stage"] for r in rows if r["group"] == group) == summary[group]
    counts = Counter(r["stage"] for r in rows)
    assert counts["primary"] + counts["pure"] + counts["security"] == 473
    assert counts["second"] == 4 and counts["open"] == 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    audit_games()
    audit_controls()
    audit_binary_example()
    print("Four paired cases, exact first-row minimax values and certificates, "
          "32 alternate starts, 480 native controls, binary mixed-row example: OK")
