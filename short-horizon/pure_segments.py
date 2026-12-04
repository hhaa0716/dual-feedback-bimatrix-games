"""Exact search over one row segment and all pure column responses."""
from bisect import bisect_left, bisect_right
from fractions import Fraction


def upper_envelope(lines):
    """Affine lines (slope, intercept); changes[k] starts the next segment."""
    slopes, intercepts, changes = [], [], []
    for slope, intercept in sorted(lines, key=lambda line: (line[0], -line[1])):
        if slopes and slope == slopes[-1]:
            continue
        while slopes:
            cross = (intercepts[-1] - intercept) / (slope - slopes[-1])
            if not changes or cross > changes[-1]:
                break
            slopes.pop()
            intercepts.pop()
            changes.pop()
        if slopes:
            changes.append(cross)
        slopes.append(slope)
        intercepts.append(intercept)
    return slopes, intercepts, changes


def pure_partners(row_payoffs, col_payoffs, left, right, target):
    """Yield (column, right weight, row regret, column regret) for every match.

    Input consists of two equal-sized rational payoff matrices, two row
    probability vectors and an additive error. Columns are numbered from zero.
    """
    left, right = tuple(map(Fraction, left)), tuple(map(Fraction, right))
    target = Fraction(target)
    lines, row_gains = [], []
    for row_values, col_values in zip(zip(*row_payoffs), zip(*col_payoffs)):
        left_row = sum(a*b for a, b in zip(left, row_values))
        right_row = sum(a*b for a, b in zip(right, row_values))
        left_col = sum(a*b for a, b in zip(left, col_values))
        right_col = sum(a*b for a, b in zip(right, col_values))
        row_gains.append((max(row_values) - left_row, left_row - right_row))
        lines.append((right_col - left_col, left_col))
    slopes, intercepts, changes = upper_envelope(lines)
    for j, ((gain, delta), (slope, intercept)) in enumerate(zip(row_gains, lines)):
        lo, hi = Fraction(0), Fraction(1)
        if delta > 0:
            hi = min(hi, (target - gain) / delta)
        elif delta < 0:
            lo = max(lo, (target - gain) / delta)
        elif gain > target:
            continue
        if lo > hi:
            continue

        # The minimizer occurs where the envelope slopes cross this slope,
        # or at the endpoint of the feasible row interval closest to the turn.
        k = bisect_left(slopes, slope)
        if k == 0:
            z = lo
        elif k == len(slopes):
            z = hi
        else:
            z = min(hi, max(lo, changes[k-1]))
        active = bisect_right(changes, z)
        col_gain = (slopes[active] - slope)*z + intercepts[active] - intercept
        if col_gain <= target:
            yield j, z, gain + delta*z, col_gain
