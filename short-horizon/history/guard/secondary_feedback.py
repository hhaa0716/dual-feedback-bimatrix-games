"""Verify a four-LP repair using the dual of the first reference LP."""
from fractions import Fraction as F
from check import N, TARGET, basis, dot, game, mix, regrets


def check_secondary_feedback():
    R, C, _ = game()
    for t in range(N):
        primary = 1 + (t + 1) % N
        secondary = 1 + (t + 3) % N
        col = (t + 1) % N
        reference_y = mix(basis(10, col), basis(10, 8), F(1, 2))
        row_values = [dot(r, reference_y) for r in R]
        assert row_values[secondary] == 1
        assert row_values[secondary] > max(v for i,v in enumerate(row_values) if i != secondary)
        x = mix(basis(11, primary), basis(11, secondary), F(1,2))
        assert regrets(R,C,x,reference_y) == (F(21,200),F(29,200))
    assert F(29,200) < TARGET
    print("All eight phases: unique secondary feedback; midpoint regrets = 21/200, 29/200.")


if __name__ == "__main__":
    check_secondary_feedback()
