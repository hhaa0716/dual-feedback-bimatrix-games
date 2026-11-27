"""Original first-round control and prespecified synthetic distributions in the first-round solver experiment."""
import csv
import json
import platform
import sys
from collections import Counter
from pathlib import Path
from time import perf_counter

import numpy as np
import scipy
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "lp"))
from paper_lp import EXIT_TOL, TARGET, kite_exit, pure_exit, regrets, second_exit, solve_kite, weighted_regret


def security(matrix):
    rows, columns = matrix.shape
    upper = np.column_stack((-matrix.T, np.ones(columns)))
    result = linprog(
        np.r_[np.zeros(rows), -1.0],
        A_ub=upper,
        b_ub=np.zeros(columns),
        A_eq=[np.r_[np.ones(rows), 0]],
        b_eq=[1.0],
        bounds=[(0.0, None)] * rows + [(None, None)],
        method="highs-ds",
        options={"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9},
    )
    if not result.success:
        raise RuntimeError(result.message)
    x = np.maximum(result.x[:-1], 0)
    x /= x.sum()
    if abs(np.min(x @ matrix) + result.fun) > 2e-7:
        raise ArithmeticError("Security LP primal certificate failed")
    return float(np.min(x @ matrix)), x


def run_first_round(row, col):
    start = perf_counter()
    row_value, row_anchor = security(row)
    col_value, col_anchor = security(col.T)
    swapped = col_value > row_value + EXIT_TOL
    detail = {"security_row": row_value, "security_col": col_value, "swapped": swapped}
    if max(row_value, col_value) <= TARGET + EXIT_TOL:
        stage = "security"
    else:
        if swapped:
            row, col, row_anchor = col.T, row.T, col_anchor
        x = row_anchor / 4
        x[0] += 0.75
        initial = solve_kite(row, col, x)
        detail.update(anchor=row_anchor.tolist(), first_x=x.tolist(), primary=initial.value,
                      first_y=initial.y.tolist(), feedback=initial.q.tolist())
        if initial.value <= TARGET + EXIT_TOL:
            stage = "primary"
            output = kite_exit(row, col, x, initial.y)
        else:
            all_pure = weighted_regret(row.max(axis=0) - initial.q @ row,
                                       (initial.q @ col).max() - initial.q @ col, TARGET)
            detail["min_pure"] = float(np.min(all_pure))
            output = pure_exit(row, col, initial.q)
            stage = "pure"
            if output is None:
                second_start = perf_counter()
                candidate, output = second_exit(row, col, initial.q)
                detail.update(second=candidate.value, second_ms=(perf_counter()-second_start)*1000)
                stage = "second" if output is not None else "open"
        if output is not None:
            row_loss, col_loss = regrets(row, col, output.x, output.y)
            if max(row_loss, col_loss) > TARGET + 1e-9:
                raise ArithmeticError("The returned strategy fails the target")
            detail.update(returned_x=output.x.tolist(), returned_y=output.y.tolist(),
                          oriented_regrets=[row_loss, col_loss])
    detail.update(stage=stage, total_ms=(perf_counter()-start)*1000)
    return detail


def run():
    row_int = np.array([[0, 0], [1000, 0], [0, 1000]])
    col_int = np.array([[250, 250], [0, 250], [500, 250]])
    control = run_first_round(row_int / 1000, col_int / 1000)
    assert control["stage"] == "second"
    assert np.allclose(control["feedback"], [0, .5, .5])
    assert max(control["oriented_regrets"]) < 1e-12
    repeats = [run_first_round(row_int/1000, col_int/1000) for _ in range(20)]
    rng = np.random.default_rng(198530)
    cases = []

    def add(group, index, row, col):
        result = run_first_round(row, col)
        cases.append({"group": group, "instance": index, "stage": result["stage"],
                      "primary": result.get("primary"), "min_pure": result.get("min_pure"),
                      "second": result.get("second"), "total_ms": result["total_ms"]})

    for i in range(80):
        perturbed = [np.clip(a + rng.integers(-50, 51, size=a.shape), 0, 1000)/1000
                     for a in (row_int, col_int)]
        add("control_perturbation", i, *perturbed)
    for dims in [(3, 2), (4, 4), (8, 8)]:
        for family in ["grid", "binary"]:
            for i in range(80):
                if family == "grid":
                    row, col = rng.integers(0, 1001, (2, *dims))/1000
                else:
                    row, col = rng.integers(0, 2, (2, *dims)).astype(float)
                add(f"{family}_{dims[0]}x{dims[1]}", i, row, col)
    output_dir = HERE.parent / "recomputed" / "control"
    output_dir.mkdir(parents=True, exist_ok=True)
    with (output_dir/"instances.csv").open("w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(cases[0]))
        writer.writeheader()
        writer.writerows(cases)
    groups = {}
    for record in cases:
        counts = groups.setdefault(record["group"], Counter())
        counts[record["stage"]] += 1
    output = {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__,
              "constructed": control, "median_control_ms": float(np.median([r["total_ms"] for r in repeats])),
              "median_second_ms": float(np.median([r["second_ms"] for r in repeats])),
              "groups": groups}
    result_text = json.dumps(output, indent=2, allow_nan=False)
    (output_dir/"results.json").write_text(result_text+"\n", encoding="utf-8")
    print(result_text)


if __name__ == "__main__":
    run()
