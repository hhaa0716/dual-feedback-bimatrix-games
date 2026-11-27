"""Exact checks for the two coefficient identities and the loss bounds."""

from fractions import Fraction as Q
from itertools import product
from math import exp, expm1


def weights(count, gate):
    indices = range(1, count + 1)
    split = 2 * count // 3
    return [
        3 * gate / 4 if i <= split
        else 3 / ((4 - Q(3 * i, count)) * (4 - Q(3 * (i - 1), count)))
        for i in indices
    ]


def coefficients(states, gates):
    count = len(states)
    suffix = sum(a * g for a, g in zip(states, gates))
    prefix = 0
    values = []
    for state, gate in zip(states, gates):
        suffix -= state * gate
        values.append(Q(3, 4 * count) * (suffix - gate * prefix))
        prefix += state
    return values


def verify_sign_pair(states, gate):
    count = len(states)
    split = 2 * count // 3
    threshold = Q(9, 64 * count)
    values = coefficients(states, weights(count, gate))
    assert values[0] >= threshold and values[-1] <= -threshold
    for i in range(count - 1):
        if i + 1 != split:
            assert values[i] - values[i + 1] >= 2 * threshold
    j = next(j for j, v in enumerate(values) if v <= -threshold)
    i = max(i for i in range(j) if values[i] >= threshold)
    assert 1 <= j - i <= 3
    return j - i


def verify_constant_profile(count):
    split = 2 * count // 3
    state = Q(1, 2)
    gates = weights(count, Q(1))
    values = coefficients([state] * count, gates)
    assert sum(gates) == count
    tail_mass = 0
    head_mass = 0
    for i, (value, gate) in enumerate(zip(values, gates), start=1):
        if i <= split:
            h = Q(9 * (2 * (split - i) + 1), 16 * count**2)
            u = Q(3, 4) * (1 - Q(3 * (i - 1), 2 * count))
            assert value == state * h * count and u >= value > 0
            head_mass += h
        else:
            ell = (gate - Q(3, 4)) / count
            assert value == -state * ell * count
            assert 0 < ell <= Q(9 * (2 * (i - split - 1) + 1), count**2)
            tail_mass += ell
    assert head_mass == tail_mass == Q(1, 4)


def verify_two_parameters(geometric):
    group_multiplier = Q(9, 80) * Q(1, 4) * Q(1, 64)
    assert group_multiplier == Q(9, 20480)
    # With S alpha_K >= 2 the scaled endpoint error K^2 e_K is
    # bounded by 4096 K 64^(-K/64) / 126. The ratio of consecutive
    # bounds at K=192,384,... is at most 2/64^3.
    assert Q(4096 * 192, 126 * 64**3) < 1
    assert Q(2, 64**3) < 1
    count = 192
    split = 2 * count // 3
    gates = weights(count, Q(1))
    head_coefficient = (Q(9, 16) + Q(18, 64)) * geometric
    for n in (3, 4, 7, 32, 192, 100_000):
        assert Q(1, n - 2) <= Q(3, n)
        upper = float(head_coefficient / count**2 + Q(1, 2 * (n - 2)))
        for phase in (0, 0.25, 0.5, 0.75, 0.99):
            loss = 0
            for i, gate in enumerate(gates, start=1):
                rate = 64.0 ** (split - i)
                # D is the time unit. Rotating the cyclic labels makes
                # the current one zero; phase is the elapsed cell time.
                first_end = 2 - phase
                future_visits = (expm1(-2 * rate) / expm1(-n * rate)
                                 * exp(-rate * (n - phase)))
                if i <= split:
                    h = Q(9 * (2 * (split - i) + 1), 16 * count**2)
                    loss += float(h) * (exp(-rate * first_end) - future_visits)
                else:
                    ell = (gate - Q(3, 4)) / count
                    loss += float(ell) * (-expm1(-rate * first_end) + future_visits)
            assert 0 <= loss <= upper
    print("two-group constants verified exactly; 30 cyclic exponential profiles checked")


def main():
    tests = 0
    distance = 0
    for count in (3, 6, 9):
        for states in product((Q(1, 4), Q(4)), repeat=count):
            for gate in (Q(1), Q(43, 25)):
                distance = max(distance, verify_sign_pair(states, gate))
                tests += 1
    for count in (3, 6, 9, 30, 300):
        verify_constant_profile(count)
    geometric = (1 + Q(1, 64)) / (1 - Q(1, 64))**2
    coefficient = (Q(9, 16) + Q(18, 64)) * geometric + Q(1, 2)
    assert geometric == Q(4160, 3969) and coefficient < Q(3, 2)
    verify_two_parameters(geometric)
    print(f"{tests} endpoint profiles passed; greatest sampled separation {distance}")
    print(f"constant states verified; normalized upper coefficient {coefficient}")


if __name__ == "__main__":
    main()
