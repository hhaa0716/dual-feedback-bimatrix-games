"""Exact arithmetic for the finite-window bounds for a single real best column.

The small banks deliberately use inputs with changing best replies, not a claim
of a long nonterminating bimatrix game. For an arbitrary test history the
observed first-LP deficit is kept explicitly. It is zero on a failed first LP.
"""
from fractions import Fraction as Q
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def tv(x, y):
    return sum(abs(a - b) for a, b in zip(x, y)) / 2


def largest_remainder(x, denominator):
    scaled = [p * denominator for p in x]
    floors = [int(p) for p in scaled]
    remaining = denominator - sum(floors)
    order = sorted(range(len(x)), key=lambda i: (floors[i] - scaled[i], i))
    for i in order[:remaining]:
        floors[i] += 1
    return tuple(Q(p, denominator) for p in floors)


def constants(s):
    k = 3 * 2**56
    fast = k // 32
    anchor = Q(1, 4)
    a = 1 - anchor
    head_fraction = Q(2, 3)
    endpoint = 1 - s / (1 - s)
    mean_gamma = (Q(fast + 1, 2) + Q(1, 63)) / k
    lost = Q(1, 1000)
    error = Q(1, 200 * 2**24)
    lower = (2 + anchor) * s - (1 - a * head_fraction) * endpoint
    lower -= 3 * a * mean_gamma + (2 + 2 * s + a * head_fraction) * lost
    lower -= (2 + 3 * a + a * head_fraction) * error + (1 - s) * Q(1, 1000)
    return lower / (Q(k, fast) + a)


def check_history(seed):
    rng = Random(seed)
    m, n, count, horizon = 3, 4, 4, 14
    rho, s, denominator = Q(1, 4), Q(39, 200), 97
    a = 1 - rho
    round_error = Q(m, 2 * denominator)
    rates = [Q(3, 4 * 4**i) for i in range(count)]
    kernel = [[0] + [p * (1 - p)**(d-1) for d in range(1, horizon+1)] for p in rates]
    gamma = [sum(p / (p + r - p*r) for p in rates) / count for r in rates]
    for i, b in enumerate(gamma):
        assert b <= (i + 1 + Q(1, 3)) / count  # geometric ratio 4 here
    R = [tuple(Q(rng.randrange(8), 7) for _ in range(m)) for _ in range(n)]
    C = [tuple(Q(rng.randrange(8), 7) for _ in range(m)) for _ in range(n)]
    def mixture():
        t = [rng.randrange(1, 6) for _ in range(m)]
        return tuple(Q(p, sum(t)) for p in t)
    anchor = mixture()
    v_anchor = min(dot(anchor, col) for col in R)
    bank = [largest_remainder(mixture(), denominator) for _ in rates]
    old, x, j, q, errors, forward = [], [], [], [], [], []
    for t in range(horizon):
        old.append(bank)
        x.append(tuple(rho * anchor[r] + a * sum(z[r] for z in bank)/count for r in range(m)))
        xc, xr = [dot(x[-1], c) for c in C], [dot(x[-1], r) for r in R]
        j.append(max(range(n), key=xc.__getitem__))
        slope = rng.choice([Q(1, 4), Q(1), Q(2), Q(4)])
        q.append(mixture())
        separation = min(dot(q[t], R[k]) - xr[k] + slope*(max(xc)-xc[k]) for k in range(n))
        errors.append((1-s)*abs(slope - 1) + max(0, s*(1+slope)-separation))
        bank = [largest_remainder(tuple((1-p)*u+p*v for u,v in zip(z,q[t])), denominator)
                for p,z in zip(rates,bank)]
    endpoint = 1 - s/(1-s)
    for i, p in enumerate(rates):
        forward.append(sum(sum(kernel[i][t-v]*(dot(q[v],R[j[t]])-endpoint)
                               for t in range(v+1,horizon)) for v in range(horizon)))
        reverse = Q(0)
        gaps = Q(0)
        for t in range(horizon):
            same_column = [dot(z,R[j[t]]) for z in old[t]]
            W = 1-(1-p)**t
            base = rho * v_anchor + a * sum(same_column)/count
            assert dot(x[t], R[j[t]]) >= base
            current = same_column[i]
            weighted = sum(kernel[i][t-v]*dot(q[v], R[j[t]]) for v in range(t))
            initial = (1-W)*dot(old[0][i],R[j[t]])
            assert abs(current-weighted-initial) <= round_error*t
            correction = sum(kernel[i][t-v]*errors[v] for v in range(t))
            assert current >= W*(2*s+base) - 3*a*gamma[i] - (1+3*a)*horizon*round_error - correction
            reverse += current-endpoint
            gaps += current-weighted-initial + (1-W)*(dot(old[0][i],R[j[t]])-endpoint)
        assert reverse == forward[i] + gaps
        assert abs(gaps)/horizon <= 1/(horizon*p)+horizon*round_error
    return len(set(j)) > 1


if __name__ == "__main__":
    original, nearby = constants(Q(19853, 100000)), constants(Q(39, 200))
    assert original > Q(96, 100000) and nearby > Q(64, 100000)
    changed = sum(check_history(seed) for seed in range(24))
    assert changed >= 1
    print("Forward-profile lower bounds:", float(original), float(nearby))
    print("24 rational rounded histories checked,", changed, "with a change of best column.")
