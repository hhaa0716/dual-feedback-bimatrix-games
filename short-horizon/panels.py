"""Deterministic exact-payoff input panels for the short-horizon experiment.

Each record has the form (name, group, R, C). The historical RNG stream
repeats original_control/control.py in the 03A v1.0 repository. The medium
rectangles have a separate seed and never affect the earlier draws.
"""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random

import numpy as np


DATA = Path(__file__).resolve().parent / "data"


def _grid_table(array, denominator):
    if denominator == 1:
        return array.tolist()
    return [[Fraction(int(value), denominator) for value in row] for row in array]


def _normalize(raw):
    low, high = min(map(min, raw)), max(map(max, raw))
    return [[Fraction(value - low, high - low) for value in row] for row in raw]


def fis_cases():
    """Appendix A.2 of Fearnley, Igwe and Savani, arXiv:1502.04980."""
    games = json.loads((DATA / "fis_a2_raw.json").read_text(encoding="utf-8-sig"))
    for name in ("fis_a", "fis_b", "fis_c", "fis_d"):
        yield name, "fis", _normalize(games[name]["R"]), _normalize(games[name]["C"])


def permuted_case():
    """The 20-by-10 interpolant counterexample, in its original permutation."""
    rows = list(product(combinations(range(5), 2), range(2)))
    cols = list(product(range(5), range(2)))
    rng = random.Random(201190)
    rng.shuffle(rows)
    rng.shuffle(cols)
    row = [[Fraction(4 * (j in subset) + (a == b), 5)
            for j, b in cols] for subset, a in rows]
    col = [[Fraction(4 * (j not in subset) + (a == b), 5)
            for j, b in cols] for subset, a in rows]
    return "permuted_20x10", "permuted_20x10", row, col


def _random_cases(rng, shapes, repeats):
    for m, n in shapes:
        for family, denom in (("grid", 1000), ("binary", 1)):
            group = f"{family}_{m}x{n}"
            for i in range(repeats):
                row, col = rng.integers(0, denom + 1, size=(2, m, n))
                yield (f"{group}_{i:03}", group,
                       _grid_table(row, denom), _grid_table(col, denom))


def cases():
    yield from fis_cases()
    yield permuted_case()
    rng = np.random.default_rng(198530)
    row_control = np.array([[0, 0], [1000, 0], [0, 1000]])
    col_control = np.array([[250, 250], [0, 250], [500, 250]])
    for i in range(80):
        row, col = (np.clip(a + rng.integers(-50, 51, size=a.shape), 0, 1000)
                    for a in (row_control, col_control))
        yield (f"control_perturbation_{i:03}", "control_perturbation",
               _grid_table(row, 1000), _grid_table(col, 1000))
    yield from _random_cases(rng, ((3, 2), (4, 4), (8, 8)), 80)
    yield from _random_cases(np.random.default_rng(1983504), ((20, 30), (50, 80)), 8)
