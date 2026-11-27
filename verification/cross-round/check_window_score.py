"""Check the constants in the full-window score and its finite-window convention."""
from fractions import Fraction as F
from math import factorial


def coefficients(count):
    cut = 2 * count // 3
    head = [9 * F(2 * (cut - i) + 1, 16 * count**2) for i in range(1, cut + 1)]
    tail = []
    for i in range(cut + 1, count + 1):
        left, right = F(i - 1, count), F(i, count)
        mass = 1 / (4 - 3 * right) - 1 / (4 - 3 * left) - F(3, 4 * count)
        tail.append(mass)
    assert sum(head) == sum(tail) == F(1, 4)
    return head, tail


def check_truncation():
    # A shorter filter bank checks the exact contribution lost by the finite window.
    rates = [F(1, 4), F(1, 16), F(1, 64)]
    head_weights, tail_weights = coefficients(len(rates))
    horizon, cutoff, y = 32, 6, F(3, 4)
    numerator = F(0)
    for i, rate in enumerate(rates):
        contribution = 1 + y if i < len(head_weights) else -y
        outside = 1 if i < len(head_weights) else 0
        weight = head_weights[i] if i < len(head_weights) else tail_weights[i-len(head_weights)]
        infinite = contribution * (1-(1-rate)**cutoff) + outside * (1-rate)**cutoff
        finite = F(0)
        for v in range(horizon):
            for d in range(1, horizon-v):
                reward = contribution if d <= cutoff else outside
                finite += reward * rate * (1-rate)**(d-1) / horizon
        numerator += weight * (infinite-finite)
    assert numerator <= 2*sum(mass / (horizon*r) for mass, r in zip(head_weights, rates))


if __name__ == "__main__":
    check_truncation()
    assert sum(F(8**k, factorial(k)) for k in range(16)) > 101
    assert F(1, 8) / (1 + F(1, 8)) > F(1, 10)
    geometric = (1+F(1, 64))/(1-F(1, 64))**2
    assert geometric == F(4160, 3969)
    assert 1 + (F(18, 16)+F(81, 64))*geometric < 4
    for bits in (56, 72):
        count = 3 * 2**bits
        assert 6*(count//3)+30 > 2*count.bit_length()
    print("Both full-horizon constants and the finite-window truncation passed.")
