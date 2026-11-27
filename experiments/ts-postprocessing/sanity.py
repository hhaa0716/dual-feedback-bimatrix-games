"""Recompute the ordinary-LP controls and the exact rational certificates for archived strategies."""
import csv
import json
from fractions import Fraction
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np
from scipy.optimize import linprog

from compare import ROOT, TARGET, load_games, profile, solve_kite


def rational_vector(v):
    weights = [Fraction(round(w * 10**10), 10**10) for w in v]
    return [w / sum(weights) for w in weights]


def rational_table(raw):
    lo, hi = min(map(min, raw)), max(map(max, raw))
    return [[Fraction(v - lo, hi - lo) for v in row] for row in raw]


def exact_regrets(R, C, x, y):
    row_values = [sum(a*b for a,b in zip(row,y)) for row in R]
    col_values = [sum(x[i]*C[i][j] for i in range(len(x))) for j in range(len(y))]
    return (max(row_values)-sum(a*b for a,b in zip(x,row_values)),
            max(col_values)-sum(a*b for a,b in zip(y,col_values)))


def min_regret_at_row(R, C, q):
    m, n = R.shape
    col = q @ C
    deviations = np.vstack([R - q @ R, col.max() - col])
    A = np.column_stack([deviations, -np.ones(m+1)])
    res = linprog(np.r_[np.zeros(n), 1.], A_ub=A, b_ub=np.zeros(m+1),
                  A_eq=[np.r_[np.ones(n), 0.]], b_eq=[1.], method="highs-ds")
    if not res.success:
        raise RuntimeError(res.message)
    return profile(R, C, q, res.x[:-1])


def main():
    folder = ROOT / "results/fis_ts001"
    raw = json.loads((ROOT / "source_fis/games_raw.json").read_text(encoding="utf-8-sig"))
    details = json.loads((folder / "strategies.json").read_text(encoding="utf-8"))
    games = {name: (R, C) for name, R, C, _ in load_games()}
    rows, fractions = [], {}
    for detail in details:
        name = detail["game"]
        R, C = games[name]
        x0, y0 = np.asarray(detail["before"]["x"]), np.asarray(detail["before"]["y"])
        primary = solve_kite(R, C, x0)
        q = primary.q
        pre = min([profile(R, C, x0, y0).epsilon, profile(R, C, x0, primary.y).epsilon]
                  + [profile(R, C, q, y).epsilon for y in np.eye(len(y0))])
        times = []
        for _ in range(16):
            t0 = perf_counter_ns()
            ordinary = min_regret_at_row(R, C, q)
            times.append((perf_counter_ns()-t0)/1e6)
        x, y = rational_vector(detail["paper_after"]["x"]), rational_vector(detail["paper_after"]["y"])
        er, ec = exact_regrets(rational_table(raw[name]["R"]), rational_table(raw[name]["C"]), x, y)
        assert max(er, ec) < Fraction(19853, 100000)
        fractions[name] = {"x": list(map(str,x)), "y": list(map(str,y)),
                           "row_regret": str(er), "column_regret": str(ec)}
        rows.append({"game": name, "best_raw_prestage_or_TS_eps": pre,
                     "ordinary_minimax_at_q_eps": ordinary.epsilon,
                     "ordinary_minimax_at_q_ms": median(times[1:]),
                     "after_rational_row": float(er), "after_rational_col": float(ec)})
    output = ROOT / "recomputed" / "sanity"
    output.mkdir(parents=True, exist_ok=True)
    with (output / "sanity.csv").open("w", encoding="utf-8-sig", newline="") as fp:
        w = csv.DictWriter(fp, list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    (output / "rational_certificates.json").write_text(json.dumps(fractions, indent=2), encoding="utf-8")
    for line in rows:
        print(line)


if __name__ == "__main__":
    main()
