"""Finite exit tests of section 2, for normalized bimatrix games.

Uses HiGHS dual simplex in binary64, not rational arithmetic. The pure-column
exit scans columns in index order. The best-response mixing step breaks ties
by first index. A fixed HiGHS version/algorithm selects a basic solution
when the kite LP has multiple optimal primal or dual solutions.
"""
from dataclasses import dataclass

import numpy as np
from scipy.optimize import linprog


TARGET = 0.198530
REFERENCE = 0.2
REFERENCE_CUTOFF = TARGET * (1 - REFERENCE) / (1 - TARGET)
EXIT_TOL = 1e-12
LP_CHECK_TOL = 2e-7


@dataclass
class Profile:
    x: np.ndarray
    y: np.ndarray
    row_regret: float
    col_regret: float

    @property
    def epsilon(self):
        return max(self.row_regret, self.col_regret)


@dataclass
class KiteResult:
    value: float
    y: np.ndarray
    q: np.ndarray
    lam: float


def _simplex(z):
    z = np.asarray(z, dtype=float)
    if z.ndim != 1 or not z.size or not np.all(np.isfinite(z)):
        raise ValueError("expected a finite, nonempty strategy vector")
    if np.min(z) < -1e-8 or abs(z.sum() - 1) > 1e-7:
        raise ValueError("invalid simplex strategy")
    # Some numerical basic solutions include signed zero or roundoff.
    z = np.maximum(z, 0.0)
    return z / z.sum()


def regrets(R, C, x, y):
    """Both unilateral regrets, in the order row player, column player."""
    row_payoffs = R @ y
    col_payoffs = x @ C
    return (max(0.0, float(row_payoffs.max() - x @ row_payoffs)),
            max(0.0, float(col_payoffs.max() - col_payoffs @ y)))


def profile(R, C, x, y):
    x, y = _simplex(x), _simplex(y)
    return Profile(x, y, *regrets(R, C, x, y))


def weighted_regret(row_regret, col_regret, p):
    return ((1 - p) * np.maximum(row_regret, col_regret)
            + p * np.minimum(row_regret, col_regret))


def solve_kite(R, C, x, p=TARGET):
    """Minimize Psi_p over the column simplex at the supplied row strategy.

    The optional feedback q is always returned. In the paper it is used only
    if the primary exit fails. lam is the dual weight on column regret, so
    (1-lam)*(q-x)@R + lam*(max(x@C) - x@C) >= value in every column.
    """
    if not (0 < p <= 0.5):
        raise ValueError("paper's kite weight must satisfy 0 < p <= 1/2")
    x = _simplex(x)
    m, n = R.shape
    if C.shape != (m, n) or x.size != m:
        raise ValueError("incompatible game/row strategy dimensions")
    advantage = R - x @ R
    col_values = x @ C
    col_loss = col_values.max() - col_values

    # Variables (y, xi, t). xi is the maximum row deviation. The final
    # two rows impose the two orderings of the weighted regret.
    lhs = np.zeros((m + 2, n + 2))
    lhs[:m, :n] = advantage
    lhs[:m, n] = -1
    lhs[m, :n], lhs[m, n:] = p * col_loss, (1 - p, -1)
    lhs[m + 1, :n], lhs[m + 1, n:] = (1 - p) * col_loss, (p, -1)
    simplex_row = np.zeros((1, n + 2))
    simplex_row[0, :n] = 1
    cost = np.zeros(n + 2)
    cost[-1] = 1
    result = linprog(cost, A_ub=lhs, b_ub=np.zeros(m + 2),
                     A_eq=simplex_row, b_eq=[1],
                     bounds=[(0, None)] * n + [(None, None)] * 2,
                     method="highs-ds", options={"dual_feasibility_tolerance": 1e-9,
                                                "primal_feasibility_tolerance": 1e-9})
    if not result.success:
        raise RuntimeError(result.message)
    y = _simplex(result.x[:n])
    multipliers = -result.ineqlin.marginals
    rows = np.maximum(multipliers[:m], 0)
    row_mass = float(rows.sum())
    lam = float(p * multipliers[m] + (1 - p) * multipliers[m + 1])
    if row_mass <= 0 or abs(row_mass + lam - 1) > LP_CHECK_TOL:
        raise ArithmeticError("invalid kite dual weights")
    q = rows / row_mass
    primal = float(weighted_regret(*regrets(R, C, x, y), p))
    dual = float(((1 - lam) * (q @ advantage) + lam * col_loss).min())
    if max(abs(primal - result.fun), abs(dual - result.fun)) > LP_CHECK_TOL:
        raise ArithmeticError("kite primal/dual value failed independent residual check")
    return KiteResult(primal, y, q, lam)


def kite_exit(R, C, x, y):
    """Apply the paper's best-response mixing at target s, if permitted."""
    candidate = profile(R, C, x, y)
    if weighted_regret(candidate.row_regret, candidate.col_regret, TARGET) > TARGET + EXIT_TOL:
        return None
    x, y = candidate.x, candidate.y
    if candidate.row_regret > TARGET:
        keep = TARGET / candidate.row_regret
        x = keep * x
        x[int(np.argmax(R @ y))] += 1 - keep
    elif candidate.col_regret > TARGET:
        keep = TARGET / candidate.col_regret
        y = keep * y
        y[int(np.argmax(x @ C))] += 1 - keep
    else:
        return candidate
    output = profile(R, C, x, y)
    if output.epsilon > TARGET + 2e-11:
        raise ArithmeticError("best-response mixing failed regret check")
    return output


def pure_exit(R, C, q):
    """Return the first certified pure-column exit at q, if any."""
    col_payoffs = q @ C
    row_loss = R.max(axis=0) - q @ R
    col_loss = col_payoffs.max() - col_payoffs
    good = np.flatnonzero(weighted_regret(row_loss, col_loss, TARGET) <= TARGET + EXIT_TOL)
    if not good.size:
        return None
    y = np.zeros(R.shape[1])
    y[good[0]] = 1
    return kite_exit(R, C, q, y)


def second_exit(R, C, q):
    """The new LP alone, conditional on the supplied common feedback q."""
    result = solve_kite(R, C, q, REFERENCE)
    candidate = None
    if result.value <= REFERENCE_CUTOFF + EXIT_TOL:
        candidate = kite_exit(R, C, q, result.y)
    return result, candidate
