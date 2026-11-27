"""Paired tests of the first-round LPs on the four Fearnley–Igwe–Savani games."""
import argparse
import csv
import json
import platform
import sys
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np
import scipy

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "lp"))
from paper_lp import TARGET, kite_exit, profile, pure_exit, second_exit, solve_kite

REPORT_TOL = 1e-9


def load_games():
    raw = json.loads((ROOT / "source_fis/games_raw.json").read_text(encoding="utf-8-sig"))
    games = []
    for name, entry in raw.items():
        def normalize(key):
            table = np.array(entry[key], dtype=float)
            return (table - table.min()) / np.ptp(table)
        games.append((name, normalize("R"), normalize("C"), None))
    return games



def timed(function, repeats):
    durations = []
    for _ in range(repeats):
        t0 = perf_counter_ns()
        output = function()
        durations.append((perf_counter_ns() - t0) / 1e6)
    return output, median(durations)


def keep(incumbent, candidate):
    if candidate is not None and candidate.epsilon < incumbent.epsilon:
        return candidate
    return incumbent


def shared_stages(R, C, x):
    first = solve_kite(R, C, x)
    early = kite_exit(R, C, x, first.y)
    if early is not None:
        return "first_lp", early, first.q
    early = pure_exit(R, C, first.q)
    return ("pure_at_dual" if early is not None else "need_second"), early, first.q


def compare_case(name, R, C, solver, start, inc, base_ms, repeats):
    base = {"game": name, "m": len(R), "n": R.shape[1], "baseline": solver,
            "start": start, "base_row": inc.row_regret, "base_col": inc.col_regret,
            "base_eps": inc.epsilon, "baseline_ms": base_ms, "direct_pure_eps": inc.epsilon,
            "direct_called": 0, "direct_V": "", "direct_success": 0, "direct_ms": 0.0,
            "paper_before_stage": "baseline_already_passed", "paper_before_ms": 0.0,
            "paper_called": 0, "paper_V": "", "paper_success": 0, "paper_extra_ms": 0.0}
    outcomes = {"before": inc, "direct": inc, "paper_before": inc, "paper_after": inc}
    feedback = None
    if inc.epsilon > TARGET + REPORT_TOL:
        pure = pure_exit(R, C, inc.x)
        base["direct_pure_eps"] = keep(inc, pure).epsilon
        (res, cand), elapsed = timed(lambda: second_exit(R, C, inc.x), repeats)
        base.update(direct_called=1, direct_V=res.value,
                    direct_success=int(cand is not None), direct_ms=elapsed)
        outcomes["direct"] = keep(inc, cand)
        (stage, early, feedback), common_ms = timed(lambda: shared_stages(R, C, inc.x), repeats)
        base.update(paper_before_stage=stage, paper_before_ms=common_ms)
        outcomes["paper_before"] = keep(inc, early)
        outcomes["paper_after"] = outcomes["paper_before"]
        if stage == "need_second":
            (res, cand), extra_ms = timed(lambda: second_exit(R, C, feedback), repeats)
            base.update(paper_called=1, paper_V=res.value,
                        paper_success=int(cand is not None), paper_extra_ms=extra_ms)
            outcomes["paper_after"] = keep(inc, cand)
    for label, item in outcomes.items():
        if label != "before":
            base.update({label + "_eps": item.epsilon, label + "_row": item.row_regret,
                         label + "_col": item.col_regret})
        fresh = max(max(np.dot(R[i], item.y) for i in range(R.shape[0])) - item.x @ R @ item.y,
                    max(np.dot(item.x, C[:, j]) for j in range(R.shape[1])) - item.x @ C @ item.y)
        assert abs(fresh - item.epsilon) < 1e-10
    detail = {k: {"x": v.x.tolist(), "y": v.y.tolist()} for k, v in outcomes.items()}
    detail.update(game=name, baseline=solver, start=start,
                  primary_feedback=None if feedback is None else feedback.tolist())
    return base, detail


def save(folder, rows, details, args):
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / "paired.csv").open("w", encoding="utf-8-sig", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    (folder / "strategies.json").write_text(json.dumps(details, indent=1), encoding="utf-8")
    metadata = {"python": sys.version, "numpy": np.__version__, "scipy": scipy.__version__,
                "platform": platform.platform(), "mode": "ts", "repeats": args.repeats,
                "baseline_repeats": args.baseline_repeats, "seeds": args.seeds}
    (folder / "environment.json").write_text(json.dumps(metadata, indent=1), encoding="utf-8")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repeats", type=int, default=15)
    ap.add_argument("--baseline-repeats", type=int, default=7)
    ap.add_argument("--seeds", type=int, default=8)
    ap.add_argument("--published-four", action="store_true", help="Use only glibc seed 1")
    ap.add_argument("--label", default="fis_ts001", help="Subdirectory of recomputed/")
    args = ap.parse_args()
    if min(args.seeds, args.baseline_repeats, args.repeats) < 1:
        ap.error("repeats and seeds must be positive")
    games = load_games()
    solve_kite(games[0][1], games[0][2], np.full(5, 0.2))  # warm the HiGHS backend
    from ts_adapter import ts_candidates

    rows, details = [], []
    for name, R, C, given in games:
        for solver, start, candidate, latency in ts_candidates(R, C, given, args):
            row, detail = compare_case(name, R, C, solver, start, candidate, latency, args.repeats)
            rows.append(row)
            details.append(detail)
            print(row["game"], row["baseline"], row["start"], round(row["base_eps"], 6),
                  round(row["direct_eps"], 6), row["paper_before_stage"],
                  round(row["paper_before_eps"], 6), round(row["paper_after_eps"], 6), flush=True)
    save(ROOT / "recomputed" / args.label, rows, details, args)


if __name__ == "__main__":
    main()
