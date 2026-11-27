"""Exact arithmetic checks for the constant-profile minimax theorem (Python 3)."""

from fractions import Fraction as F


def support(eta, s, A, B):
    """Enumerate every square corner and half-plane/edge intersection."""
    points = {(x, y) for x in (0, 1) for y in (0, 1)}
    for edge in (0, 1):
        points.add((edge, (1 - s - (1 - eta) * edge) / eta))
        points.add(((1 - s - eta * edge) / (1 - eta), edge))
    feasible = [(x, y) for x, y in points if 0 <= x <= 1 and 0 <= y <= 1
                and (1 - eta) * x + eta * y <= 1 - s]
    return max(A * x + B * y for x, y in feasible)


def gate_witness_integral(gate, gamma, h, head, tail):
    """Integrate A X + B Y from the defining coefficients for a step gate."""
    n = len(gate)
    assert sum(gate) == n
    a = 1 - gamma
    value = F(0)
    G0 = F(0)
    for j, g in enumerate(gate):
        u0, u1 = F(j, n), F(j + 1, n)
        boundaries = sorted({u0, u1, min(u1, max(u0, h))})
        for left, right in zip(boundaries, boundaries[1:]):
            mid = (left + right) / 2
            G = G0 + (mid - u0) * g
            A = g - a * (G + mid * g)
            B = a * (1 - G - mid * g)
            X, Y = head if mid < h else tail
            # Exact midpoint integration of an affine function on this piece.
            value += (right - left) * (A * X + B * Y)
        G0 += (u1 - u0) * g
    assert G0 == 1
    return value


def optimal_residual(s):
    return (2 - 12 * s + 9 * s**2) / (4 * (1 - s))


def check():
    gates = [[F(1)], [F(0), F(2)], [F(3), F(0), F(0)],
             [F(i, 2) for i in [1, 5, 0, 1, 3]]]
    for n in (5, 9, 17):
        weights = [F((j**2 + 3 * j + 11) % 17) for j in range(n)]
        gates.append([w * n / sum(weights) for w in weights])
    witness_checks = support_checks = 0
    for s in [F(1, 100), F(1, 8), F(3, 20), F(19, 100), F(1, 5)]:
        lam = 1 - s / (1 - s)
        benchmark = optimal_residual(s)
        assert (1 + lam) / 4 - 9 * s / 4 == benchmark
        for gate in gates:
            for gamma in [F(0), F(1, 50), F(1, 8), F(6, 25), F(1, 4)]:
                h = 1 / (2 * (1 - gamma))
                assert 0 < h <= F(2, 3)
                first = gate_witness_integral(gate, gamma, h, (1, lam), (0, 0))
                second = gate_witness_integral(gate, gamma, h, (lam, 1), (0, 0))
                assert (first + second) / 2 == (1 + lam) / 4
                assert ((first + second) / 2 - (2 + gamma) * s == benchmark) == (gamma == F(1, 4))
                assert (first + second) / 2 - (2 + gamma) * s >= benchmark
                witness_checks += 1
            for z in [F(1, 2), F(5, 9), F(3, 4), F(8, 9), F(1)]:
                gamma = z**2
                h = 1 / (1 + z)
                x = 1 - lam * (1 - z) / z
                assert 0 <= x <= 1
                val = gate_witness_integral(gate, gamma, h, (1, lam), (x, 0))
                assert val == z**2 + lam * (1 - z)**2
                assert val - (2 + gamma) * s >= benchmark
                assert (val - (2 + gamma) * s == benchmark) == (z == F(1, 2))
                witness_checks += 1

        a, h = F(3, 4), F(2, 3)
        assert a * h == F(1, 4) / (1 - a * h)
        assert F(1, 4) / (1 - a) == 1
        head_mass = a * h - a * a * h * h
        assert head_mass == F(1, 4)
        for j in range(17):
            eta = s + (1 - 2 * s) * F(j, 16)
            factor = 2 - s / max(eta, 1 - eta)
            assert support(eta, s, 1, 1) == factor
            assert head_mass * factor - F(9, 4) * s <= benchmark
            assert (head_mass * factor - F(9, 4) * s == benchmark) == (j in (0, 16))
            for k in range(19):
                u = F(k, 18)
                if u <= h:
                    g, G = a, a * u
                else:
                    g, G = F(3, 16) / (1 - a * u)**2, F(1, 4) / (1 - a * u)
                A, B = g - a * (G + u * g), a * (1 - G - u * g)
                if u <= h:
                    assert A == B == a * (1 - 2 * a * u) and A >= 0
                    assert support(eta, s, A, B) == A * factor
                else:
                    assert A == 0 and B == a - g <= 0
                    assert support(eta, s, A, B) == 0
                support_checks += 1
    assert optimal_residual(F(3, 20)) == F(161, 1360)
    assert optimal_residual(F(195262145875, 10**12)) > 0
    assert optimal_residual(F(195262145876, 10**12)) < 0
    print(f"PASS: {witness_checks} rational witnesses and {support_checks} support checks")
    print("exact residual at 3/20 = 161/1360")
    print("sharp zero bracket = (0.195262145875, 0.195262145876)")


if __name__ == "__main__":
    check()
