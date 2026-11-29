"""Exact checks for three sampling measures in the localized ancestry estimate."""

from fractions import Fraction as F


def tail_cdf(x):
    return max(F(0), 1 / (2 * (1 - F(3, 4) * x)) - 1)


def grid_checks(k):
    assert k % 3 == 0
    tail = [tail_cdf(F(i + 1, k)) - tail_cdf(F(i, k)) for i in range(k)]
    head = [F(3, 2 * k) if i < 2 * k // 3 else 0 for i in range(k)]
    atom = [int(i == 2 * k // 3 + min(19, k // 3 - 1)) for i in range(k)]
    for outer, beta, shift in ((tail, F(1, 6), 0),
                               ([(a + b) / 2 for a, b in zip(tail, head)], F(1, 3), F(1, k)),
                               ([(a + b) / 2 for a, b in zip(tail, atom)], F(1, 3), F(1, k))):
        assert sum(outer) == 1
        for lags in (1, 2, 3, 6, 12, 64):
            cum_mass = F(0)
            for i, mass in enumerate(outer):
                x, y = F(i, k), F(i + 1, k)
                # Maximal branch among the outer draw and lags uniform draws.
                maximum_mass = (cum_mass + mass) * y ** lags - cum_mass * x ** lags
                assert maximum_mass <= mass * (1 + lags * (beta + shift))
                cum_mass += mass


def check_ledger(s, beta, limit):
    g, rho = F(3, 4), F(1, 4)
    ell = s / (1 - s)
    nu = F(1, 10**9)
    excess_bound = rho - ell + limit
    scaled_deficit = ( (1 - s) * excess_bound + 3 * nu ) / ell + nu
    assert 0 < scaled_deficit < F(1, 4)
    remainder = 1 - scaled_deficit / g
    h = g * (4 - remainder ** 2 / (1 - g * remainder))
    gap = s + 5 * ell - 1 - scaled_deficit / g - h / 4 - (4 + 16 * beta) * limit
    assert gap > F(1, 10**5)
    return float(gap)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    for k in (6, 12, 24, 72, 96):
        grid_checks(k)
    k = 3 * 2**72
    minimum_duration = 2**36
    upper_invalid = F(67, 10**16) + F(32 * 72, k)
    assert upper_invalid < F(7, 10**15)
    assert F(10**16 + 1, minimum_duration * 64**32) < F(1, 10**52)
    assert F(15, 4) * F(3, 2) / (40 * 2**30) < F(14, 10**11)
    for s in (F('.19835'), F('.19836')):
        print('s=', float(s), 'tail excess .0164 gap', check_ledger(s, F(1, 6), F('.0164')),
              'joint excess .0146 gap', check_ledger(s, F(1, 3), F('.0146')))
