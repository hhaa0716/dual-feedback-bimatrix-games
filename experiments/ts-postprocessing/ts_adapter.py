import sys
from pathlib import Path
from statistics import median
from time import perf_counter_ns

import numpy as np

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "baseline"))
sys.path.insert(0, str(ROOT / "lp"))
from paper_lp import profile
from ts_solver import solve_ts


def ts_candidates(R, C, given, args):
    runs = [(f"glibc_{seed}", seed, None) for seed in range(1, args.seeds + 1)]
    runs.append(("uniform", 1, (np.full(R.shape[0], 1 / R.shape[0]),
                                np.full(R.shape[1], 1 / R.shape[1]))))
    if args.published_four:
        runs = runs[:1]
    if given is not None:
        runs.append(("published_start", 1, (given.x, given.y)))
    for name, seed, start in runs:
        solve_ts(R, C, seed=seed, start=start, delta=0.001)  # warm-up, same start
        times = []
        for _ in range(args.baseline_repeats):
            begin = perf_counter_ns()
            x, y = solve_ts(R, C, seed=seed, start=start, delta=0.001)
            result = profile(R, C, x, y)
            times.append((perf_counter_ns() - begin) / 1e6)
        yield "TS_delta_0.001", name, result, median(times)
