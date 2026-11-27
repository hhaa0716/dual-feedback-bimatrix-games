"""Audit the shared-selector relaxation with the filter's geometric lag laws.

No game trajectory is generated here.  The selected payoff at each lag may be
chosen freely in one common closed polygon.  Fractions are exact.  Large powers
are enclosed by outward-rounded integer arithmetic; floats only format output.
"""

from fractions import Fraction as F


GRID = 2**384


def scale_cells(K, p_first):
    if K < 3 or K % 3 or not 0 < p_first < 1:
        raise ValueError("K must be a positive multiple of three, 0 < p_first < 1")
    head, tail = [], []
    split = 2 * K // 3
    p = p_first
    for i in range(K):
        a, b = F(i, K), F(i + 1, K)
        if i < split:
            # Integrate A=B=3/4-9u/8.
            weight = 3 * (b - a) / 4 - 9 * (b*b - a*a) / 16
            distance = split - 1 - i
            assert weight == F(9 * (2 * distance + 1), 16 * K*K)
            head.append((weight, p))
        else:
            # Integral of g-3/4, with the exact primitive G(u)=1/(4-3u).
            weight = 1 / (4 - 3*b) - 1 / (4 - 3*a) - 3 * (b - a) / 4
            distance = i - split
            assert F(9 * (2 * distance + 1), 8 * K*K) <= weight
            assert weight <= F(9 * (2 * distance + 1), K*K)
            tail.append((weight, p))
        p /= 64
    assert sum(w for w, _ in head) == sum(w for w, _ in tail) == F(1, 4)
    return head, tail


def multiply_positive(left, right):
    """Multiply intervals in [0,1] on an integer grid."""
    return left[0] * right[0] // GRID, (left[1] * right[1] + GRID - 1) // GRID


def bounded_pow(value, exponent):
    n = GRID * value.numerator
    base = n // value.denominator, -(-n // value.denominator)
    result = (GRID, GRID)
    while exponent:
        if exponent & 1:
            result = multiply_positive(result, base)
        exponent //= 2
        if exponent:
            base = multiply_positive(base, base)
    return F(result[0], GRID), F(result[1], GRID)


def survival(cells, n, density=False):
    """Enclose the mass at lags >=n, or at n when density=True."""
    lo, hi = F(0), F(0)
    for weight, p in cells:
        if density:
            weight *= p
        a, b = bounded_pow(1 - p, n)
        lo += weight * a
        hi += weight * b
    return lo, hi


def crossing_and_mass(K, p_first):
    head, tail = scale_cells(K, p_first)

    def head_larger(n):
        h_lo, h_hi = survival(head, n, True)
        l_lo, l_hi = survival(tail, n, True)
        if h_lo > l_hi:
            return True
        if h_hi < l_lo:
            return False
        raise ArithmeticError(f"Indeterminate sign at lag {n}")

    assert head_larger(0)
    lower, upper = 0, 1
    while head_larger(upper):
        lower, upper = upper, 2 * upper
    while upper - lower > 1:
        mid = (upper + lower) // 2
        if head_larger(mid):
            lower = mid
        else:
            upper = mid
    # min(H,L) uses L before the switch and H afterwards.
    h_lo, h_hi = survival(head, upper)
    l_lo, l_hi = survival(tail, upper)
    lo = K*K * (h_lo + F(1, 4) - l_hi)
    hi = K*K * (h_hi + F(1, 4) - l_lo)
    assert F(9, 512) <= lo <= hi < 1
    assert hi - lo < F(1, 10**12)
    return upper, lo, hi


def vertices(eta, deficit):
    """Vertices of the unit square clipped by (1-eta)X+eta Y<=1-deficit."""
    return [(0, 0), (1, 0), (1, 1 - deficit / eta),
            (1 - deficit / (1 - eta), 1), (0, 1)]


def support_checks():
    # The signed coefficients cover positive, zero and negative H-L.
    head, tail = scale_cells(3, F(1, 2))
    pairs = [(F(3), F(1)), (F(2), F(2)), (F(1), F(3))]
    for d in (0, 1, 2, 9, 17, 60, 96, 300, 560):
        pairs.append(tuple(sum(w*p*(1-p)**d for w, p in cells)
                           for cells in (head, tail)))
    checked = 0
    for s in (F(1, 20), F(19853, 100000), F(1, 5)):
        lam = 1 - s / (1-s)
        for r in (s, F(1, 5)):
            b = s * (1-r) / (1-s)
            for H, L in pairs:
                optimum = H + lam * max(0, H-L)
                for i in range(21):
                    eta = r + (1 - 2*r) * F(i, 20)
                    scores = [H*x + (H-L)*y for x, y in vertices(eta, b)]
                    assert max(scores) <= optimum
                    if eta == 1-r:
                        assert max(scores) == optimum
                    checked += 1
                # Opposite weight endpoints do tie for the isolated head score.
                for eta in (r, 1-r):
                    assert max(x+y for x, y in vertices(eta, b)) == 1+lam
                if H > L:
                    assert H + (H-L)*lam == optimum
                    assert H*lam + (H-L) < optimum
                elif H < L:
                    assert optimum == H and (H-L) < 0
    return checked


def main():
    count = support_checks()
    ratio = F(1, 64)
    geometric_moment = (1 + ratio) / (1 - ratio)**2
    assert (F(9,16) + F(18,64)) * geometric_moment < 1
    print(f"Shared-selector polygon support: {count} exact pointwise checks.")
    for K in (3, 6, 9, 12):
        for p in (F(1, 2), F(1, 7)):
            switch, lo, hi = crossing_and_mass(K, p)
            print(f"K={K:2d}, p1={p}: first late lag {switch}, "
                  f"K^2 overlap {float((lo+hi)/2):.10f} (roundoff interval < 1e-12)")
    print("All checks passed for the geometric laws and the shared-selector model.")


if __name__ == "__main__":
    main()
