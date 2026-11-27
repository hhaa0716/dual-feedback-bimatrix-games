"""Run the authors' C implementation of TS with a deterministic start.

Upstream: https://github.com/bimatrix-games/eps-nash-algos at
9bf494e173d7dee8214b7c943164057fe97dece6. See build_ts.py for setup.
solve_ts returns only strategies. solve_ts_detailed also returns iterations.
"""
from ctypes import CDLL, c_double, c_int, c_long
from functools import lru_cache
import os
from pathlib import Path

import numpy as np


@lru_cache(maxsize=1)
def _backend():
    root = Path(__file__).resolve().parent
    native_path = os.environ.get('FIS_CPLEX_DLL')
    if native_path is None:
        native_path = (root / 'cplex_path.local').read_text(encoding='utf-8').strip()
    cplex = CDLL(str(native_path))
    handle = CDLL(str(root / 'fis_ts.dll'))
    ptr = np.ctypeslib.ndpointer(np.float64, flags='C_CONTIGUOUS')
    handle.fis_ts.argtypes = [c_int, c_int, ptr, ptr, ptr, ptr, c_double, ptr, ptr]
    handle.fis_ts.restype = c_long
    return cplex, handle


def _glibc_rand(seed, count):
    """The integer outputs of glibc rand() for seeds in [0, 2**31-1]."""
    if not 0 <= seed < 2**31:
        raise ValueError('seed must be nonnegative and less than 2**31')
    history = [seed or 1]
    for _ in range(30):
        history.append(16807 * history[-1] % 2147483647)
    history.extend(history[:3])
    for i in range(34, 344 + count):
        history.append((history[i-31] + history[i-3]) % 2**32)
    return np.array([value >> 1 for value in history[344:]], dtype=np.float64)


def _normalize(matrix):
    low = matrix.min()
    span = matrix.max() - low
    if span == 0:
        return np.zeros_like(matrix)
    return np.ascontiguousarray((matrix - low) * (1. / span))


def _repair_solver_roundoff(strategy):
    # CPLEX's default primal LP feasibility tolerance is 1e-6.  Returned
    # strategies must belong to the simplex before their regret is measured.
    tol = 1.00001e-6
    if (not np.isfinite(strategy).all() or strategy.min() < -tol or
            abs(strategy.sum() - 1.) > tol):
        raise ValueError('TS returned a profile outside CPLEX primal feasibility tolerance')
    if strategy.min() < 0 or abs(strategy.sum() - 1.) > 1e-14:
        strategy = np.maximum(strategy, 0.)
        strategy /= strategy.sum()
    return strategy


def solve_ts_detailed(R, C, seed=1, start=None, delta=0.001):
    """Return (row strategy, column strategy, iteration count), with TS's
    per-player min-max payoff scaling. `start` may be a pair (x, y).

    Default start reconstructs the published implementation's normalized
    sample of independent rand() outputs under glibc; default seed is 1.
    """
    R, C = np.asarray(R, dtype=float), np.asarray(C, dtype=float)
    if R.ndim != 2 or R.shape != C.shape or min(R.shape) < 1:
        raise ValueError('payoff tables must have the same nonempty shape')
    if not np.isfinite(R).all() or not np.isfinite(C).all() or not 0 < delta <= 1:
        raise ValueError('expected finite payoff tables and delta in (0,1]')
    m, n = R.shape
    if start is None:
        draws = _glibc_rand(seed, m+n)
        ar, ac = draws[:m], draws[m:]
        start = (ar * (1. / sum(ar)), ac * (1. / sum(ac)))
    x0, y0 = (np.ascontiguousarray(a, dtype=float) for a in start)
    if x0.shape != (m,) or y0.shape != (n,) or any(
            not np.isfinite(a).all() or a.min() < 0 or abs(a.sum()-1.) > 1e-8 for a in (x0,y0)):
        raise ValueError('invalid start')
    x, y = np.empty(m), np.empty(n)
    _, handle = _backend()
    count = handle.fis_ts(m, n, _normalize(R), _normalize(C), x0, y0, delta, x, y)
    if count <= 0:
        raise ValueError('TS failed to return a valid probability profile')
    return _repair_solver_roundoff(x), _repair_solver_roundoff(y), count


def solve_ts(R, C, seed=1, start=None, delta=0.001):
    return solve_ts_detailed(R, C, seed=seed, start=start, delta=delta)[:2]
