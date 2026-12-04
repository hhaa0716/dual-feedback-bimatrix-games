"""Search the midpoints of recent row feedbacks and primary column strategies."""
from itertools import combinations_with_replacement


def _midpoints(records, side):
    """Include old observations themselves by taking a midpoint with repetition."""
    seen = set()
    for left, right in combinations_with_replacement(records, 2):
        a, b = left[side], right[side]
        v = tuple(a) if a == b else tuple((p + q) / 2 for p, q in zip(a, b))
        if v not in seen:
            seen.add(v)
            yield (left[0], right[0]), v


def _dot(x, y):
    return sum(p * q for p, q in zip(x, y) if p and q)


def find_midpoint_certificate(R, C, records, target):
    """The records contain (round, q, y). Check all candidate pairs exactly."""
    candidates = []
    for indices, y in _midpoints(records, 2):
        row_payoffs = [_dot(row, y) for row in R]
        candidates.append((indices, y, row_payoffs, max(row_payoffs)))

    for row_indices, x in _midpoints(records, 1):
        column_payoffs = [_dot(x, column) for column in zip(*C)]
        best_column = max(column_payoffs)
        for col_indices, y, row_payoffs, best_row in candidates:
            if (best_row - _dot(x, row_payoffs) <= target
                    and best_column - _dot(y, column_payoffs) <= target):
                return x, y, row_indices, col_indices
    return None
