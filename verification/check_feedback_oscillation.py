"""Exact arithmetic checks of the high-odds oscillation threshold."""
from fractions import Fraction as F
from itertools import product


def compare_threshold(s):
    gamma = F(1, 4)
    b = F(4, 5) * s / (1 - s)
    lower = b * F(18, 7)
    upper = 1 - gamma * s - (1 - gamma) * F(5, 8) * F(19, 20)
    return lower - upper


def witness_bounds():
    # First six terms of exp(3) furnish an exact lower bound >16.
    term = total = F(1)
    for i in range(1, 6):
        term *= F(3, i)
        total += term
    assert total > 16
    assert F(2, 3) * (1 - F(1, 16)) == F(5, 8)
    assert compare_threshold(F(684, 3445)) == F(39021427, 8522433920)
    assert compare_threshold(F(3977, 20000)) == F(8403987, 1495480000)
    assert compare_threshold(F(684, 3445)) > F(1, 250)
    assert F(3, 4) / (200 * 2**24) < F(1, 250)
    s = F(684, 3445)
    b = F(4, 5) * s / (1 - s)
    gap = F(18, 7) * b - (F(1, 2) - s / 4 + F(1, 250))
    assert gap == F(91992636, 1664537875)
    assert gap > F(11, 210) > F(1, 20)
    assert (1 + F(1, 200 * 2**24)) / 256 < F(1, 250)
    delta = F(1, 2**24)
    assert 2 * F(3, 4) * (delta/40 + delta/200) < F(1, 8) < b
    assert F(18, 7)*b > F(1, 2) + F(1, 250)
    ell = s / (1-s)
    c = ell - (1-s)/4
    assert c == F(1802399, 38046580)
    assert F(3, 64) + F(45, 64) * (1+delta/200)/2048 < c
    for zi in (F(i, 100) for i in range(101)):
        assert ell*max(1, (1-zi)/(1-s)) >= (1-zi)/4 + c


def recurrence():
    # Two rational Euler rates and two rows. 0,1/3,1 are probabilities on row 1.
    rates = [F(1, 3), F(1, 7)]
    gamma = F(1, 4)
    steps = 4
    for path in product([F(0), F(1, 3), F(1)], repeat=steps + 1):
        for jpay in product([F(0), F(2, 3), F(1)], repeat=2):
            mean = lambda x: x * jpay[0] + (1 - x) * jpay[1]
            raw = []
            for q in rates:
                x = F(1, 2)
                for u in path[:-1]:
                    x = (1 - q) * x + q * u
                raw.append(x)
            z = F(2, 3)
            x = gamma * z + (1 - gamma) * sum(raw) / len(raw)
            u = path[-1]
            for m in range(1, steps + 1):
                weights = [
                    sum(q * (1 - q)**i for q in rates) / len(rates)
                    for i in range(m)
                ]
                w = sum(weights)
                weighted_distance = sum(
                    p * abs(u - path[-2 - i]) for i, p in enumerate(weights)
                )
                bound = 1 - gamma * mean(z) - (1 - gamma) * (w - weighted_distance)
                assert mean(u) - mean(x) <= bound


def block_check():
    # Exhaustive two-action, two-column toy bank, including simplex rounding.
    # This checks the telescoping identity independently of the high-odds
    # implication; no claim that all of these artificial paths are game orbits.
    runs = 0
    rates = [F(1, 2), F(1, 3), F(1, 9)]
    actions = [F(1, 5), F(4, 5)]
    for path in product(actions, repeat=7):
        for denominator in (5, 17):
            states = [F(2,5)] * len(rates)
            rows = []
            projected = []
            delta = F(1, 2*denominator)
            for u in path:
                rows.append(states.copy())
                projected.append(F(1,4)*F(2,5)+F(3,4)*sum(states)/3)
                for i, q in enumerate(rates):
                    exact = (1-q)*states[i]+q*u
                    states[i] = F(round(exact*denominator), denominator)
                    assert abs(states[i]-exact) <= delta
            for b in range(1, len(path)+1):
                for R1,R2 in ((F(1),F(1,5)), (F(0),F(1))):
                    def gain(p):
                        return p*R1 + (1-p)*R2
                    ua = sum(map(gain,path[:b])) / b
                    xa = sum(map(gain,projected[:b])) / b
                    for i,q in enumerate(rates):
                        current = sum(gain(row[i]) for row in rows[:b]) / b
                        assert ua-current <= (F(1,b)+delta)/q
                    anchor_gain = gain(F(2,5))
                    assert ua-xa <= 1-F(1,4)*anchor_gain-F(1,2)+F(1,2)*(F(1,b)+delta)/rates[1]
                    runs += 1
    return runs


if __name__ == "__main__":
    witness_bounds()
    recurrence()
    print("Verified the rational margins, 8,748 one-step memory bounds, and",
          block_check(), "rounded interval bounds.")
