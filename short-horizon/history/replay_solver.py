"""Replay eight actual primary and reference LPs on the public nine-row game."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

from verify_windows import average, mix, S


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="03A repository checkout")
    args = parser.parse_args()
    short = args.repo.resolve() / "short-horizon"
    sys.path.insert(0, str(short))
    from linebench.run import interval_on_segment
    import numpy as np
    import solver

    path = short / "linebench/linecounter/game.json"
    data = json.loads(path.read_text(encoding="utf8"))
    R, C = ([[F(v) for v in row] for row in data[name]] for name in ("R","C"))
    A, B = (np.asarray(m, dtype=float) for m in (R,C))
    rv, anchor, row_dual = solver.security(A)
    cv, _, _ = solver.security(B.T)
    assert rv > max(cv, float(S))
    xs, qs, ys, report = [], [], [], []
    branch = solver.pure(len(R), 0)
    calls = 2

    def losses(x, y):
        return list(map(str, solver.losses(R, C, x, y)[:2]))

    for t in range(8):
        x = mix([F(1,4), F(3,4)], [anchor, branch])
        primal = solver.solve_kite(A, B, np.asarray(x,dtype=float), float(S))
        y = solver.from_lp(primal.y)
        q = solver.from_lp(primal.q)
        calls += 1
        assert q == solver.pure(len(R), 1 + (t+1) % 8)
        assert primal.value > float(S)
        assert interval_on_segment(R, C, x, q, y, S) is None
        ref = solver.solve_kite(A, B, np.asarray(q,dtype=float), float(solver.REF))
        assert ref.value > float(solver.REF_CUTOFF)
        xs.append(x)
        qs.append(q)
        ys.append(y)
        candidates = {"equal_centers_primals": losses(average(xs), average(ys)),
                      "equal_feedbacks_primals": losses(average(qs), average(ys)),
                      "equal_feedbacks_latest": losses(average(qs), ys[-1])}
        if t == 0:
            candidates["security_primal_dual"] = losses(anchor, row_dual)
            candidates["security_anchor_first_primal"] = losses(anchor, y)
        if t == 3:
            candidates["four_crossed"] = losses(average([qs[0], qs[3]]), average(ys[:2]))
        report.append({"round": t+1, "lp_calls_through_primary":calls,
                       "candidates":candidates})
        calls += 1
        branch = solver.on_grid(average([branch, q]), 10**12)

    for key, window in (("equal_centers_primals", 2), ("equal_feedbacks_primals", 5),
                        ("equal_feedbacks_latest", 5)):
        assert next(r["round"] for r in report if max(map(F,r["candidates"][key]))<=S) == window
    assert max(map(F, report[3]["candidates"]["four_crossed"])) <= S
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
