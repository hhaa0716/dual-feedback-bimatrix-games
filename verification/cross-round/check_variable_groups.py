"""Rational checks for the variable-slope column grouping."""

from fractions import Fraction as F
from itertools import product
from random import Random


def positive(value):
    return max(0, value)


def support_by_vertices(u, v, eta, b, scale):
    assert u >= 0 and 0 < b <= min(eta, 1 - eta)
    return max(
        scale * u,
        scale * (u + (1 - b / eta) * v),
        scale * ((1 - b / (1 - eta)) * u + v),
    )


def support_by_hinges(u, v, eta, b, scale):
    upper = positive(v - eta * u / (1 - eta))
    return scale * (u + (1 - b / eta) * positive(v) + b * upper / eta)


def check_grouping(s, rng):
    r = F(1, 5)
    b = s * (1 - r) / (1 - s)
    scale = F(7, 4) / (2 - s / (1 - s))
    for eta in (r, F(1, 3), F(1, 2), F(2, 3), 1 - r):
        for u, v in product((0, F(1, 10), F(7, 4)), (F(-3), 0, F(2, 5), 1, 5)):
            assert support_by_hinges(u, v, eta, b, scale) == support_by_vertices(u, v, eta, b, scale)

        for _ in range(100):
            table = [[F(rng.randrange(8), 7) for _ in range(3)] for _ in range(8)]
            pairs = [(F(rng.randrange(7), 5), F(rng.randrange(-18, 19), 6)) for _ in table]
            singles = sum(sum(row) * support_by_vertices(*p, eta, b, scale) for row, p in zip(table, pairs))
            grouped = 0
            loss = 0
            for weights in zip(*table):
                total_u = sum(w * u for w, (u, v) in zip(weights, pairs))
                total_v = sum(w * v for w, (u, v) in zip(weights, pairs))
                grouped += support_by_vertices(total_u, total_v, eta, b, scale)
                for slope, coefficient in ((0, 1 - b / eta), (eta / (1 - eta), b / eta)):
                    d = [w * (v - slope * u) for w, (u, v) in zip(weights, pairs)]
                    loss += scale * coefficient * min(sum(map(positive, d)), sum(positive(-x) for x in d))
            assert singles == grouped + loss and loss >= 0
    return scale, b


def check_band_bounds():
    f_min = F(1)
    f_max = F(9, 5)
    width = F(1, 32)
    fast = lambda f: F(3, 4) * ((1 + f) / 8 - 51 * f * width / 16)
    assert min(map(fast, (f_min, f_max))) == F(231, 2048) > F(9, 80)
    w = lambda x: F(3, 16) / (1 - F(3, 4) * x) ** 2
    assert w(1 - width) == F(3072, 1225) > F(5, 2)
    slow = F(3, 4) * (12 * width - F(5, 2) * (1 - width) / 4)
    assert slow < -F(9, 80)
    assert F(9, 80) * width / 4 == F(9, 10240)
    for a, b, omega in product([F(1), F(1, 64), F(1, 4096)], repeat=3):
        ra, ia = a * a / (a * a + omega**2), a * omega / (a * a + omega**2)
        rb, ib = b * b / (b * b + omega**2), b * omega / (b * b + omega**2)
        expected = a * b * (a*b + omega**2) / ((a*a + omega**2) * (b*b + omega**2))
        assert ra * rb + ia * ib == expected > 0


def check_crossing(rng):
    K = 96
    head = 2 * K // 3
    threshold = F(9, 64 * K)
    tail_primitive = lambda x: F(1, 4) / (1 - F(3, 4) * x)
    for f in [F(1), F(31, 20), F(43, 25)]:
        g = [F(3, 4) * f] * head + [
            K * (tail_primitive(F(i+1, K)) - tail_primitive(F(i, K))) for i in range(head, K)
        ]
        for _ in range(12):
            a = [F(rng.randint(1, 16), 4) for _ in g]
            prefix_a = 0
            suffix_ga = sum(gi*ai for gi, ai in zip(g, a))
            v = []
            for gi, ai in zip(g, a):
                suffix_ga -= gi * ai
                v.append(F(3, 4 * K) * (suffix_ga - gi * prefix_a))
                prefix_a += ai
            assert v[0] >= threshold and v[-1] <= -threshold
            for i in range(K-1):
                if i != head-1:
                    assert v[i] - v[i+1] >= 2 * threshold
            q = next(i for i, vi in enumerate(v) if vi <= -threshold)
            p = max(i for i, vi in enumerate(v[:q]) if vi >= threshold)
            assert 1 <= q - p <= 3


def main():
    rng = Random(1649)
    check_band_bounds()
    check_crossing(rng)
    for s in (F(4, 21), F(4963, 25000), F(19853, 100000)):
        scale, b = check_grouping(s, rng)
        frequency_coefficient = F(9, 10240) * scale * (1 - 5 * b)
        print(f"s={s}    C={frequency_coefficient}    C~{float(frequency_coefficient):.12g}")
    K = 3 * 2**56
    s = F(4963, 25000)
    scale = F(7, 4) / (2 - s / (1 - s))
    b = s * F(4, 5) / (1 - s)
    edge = F(2048, 63*K*2**30)
    unconditional = 9 * scale * (1-5*b) * (1-F(1, 2**30)) / (256*64**3*K**2)
    print(f"frequency boundary {edge}    ~{float(edge):.12g}")
    print(f"unconditional deduction {unconditional}    ~{float(unconditional):.12g}")
    print("All exact rational checks passed.")


if __name__ == "__main__":
    main()
