"""Exact rational checks of the mass-coordinate cone and the two-level witness."""
from fractions import Fraction as F
from itertools import product


def prefix_integral(heights, masses, used):
    result = F(0)
    for height, mass in zip(heights, masses):
        take = min(mass, used)
        result += height * take
        used -= take
    assert used == 0
    return result


def threshold_bound(heights, masses, used, threshold):
    return threshold * used + sum(
        mass * max(F(0), height - threshold)
        for mass, height in zip(masses, heights)
    )


def best_prefix_product(heights, masses, u):
    """Optimize the continuous cutoff exactly, including cuts inside a level."""
    v = sum(masses)
    used = weighted = F(0)
    best = u * v
    for height, mass in zip(heights, masses):
        # maximize (u + weighted + height*t) * (v - used - t)
        if height:
            t = (height * (v - used) - u - weighted) / (2 * height)
            t = min(mass, max(F(0), t))
        else:
            t = F(0)
        best = max(best, (u + weighted + height*t) * (v - used - t))
        weighted += mass * height
        used += mass
    return best


def check_threshold_and_perturbation():
    heights = (F(7, 4), F(1), F(1), F(0))
    nearby = (F(5, 3), F(11, 12), F(9, 10), F(1, 16))
    bound = max(abs(x - y) for x, y in zip(heights, nearby))
    profiles = cutoffs = 0
    for weights in product(range(1, 5), repeat=4):
        masses = tuple(F(w, sum(weights)) for w in weights)
        points = {F(i, 12) for i in range(13)}
        for i in range(5):
            points.add(sum(masses[:i], F(0)))
        for used in points:
            direct = prefix_integral(heights, masses, used)
            bounds = [threshold_bound(heights, masses, used, a) for a in heights]
            assert direct == min(bounds)
            cutoffs += 1
        # Taking suprema of products before comparison checks the cutoff
        # varies with the kernel. Dividing by four gives the J bound.
        for u in (F(1, 16), F(1, 2), F(2)):
            a = best_prefix_product(heights, masses, u)
            b = best_prefix_product(nearby, masses, u)
            assert abs(a - b) <= bound / 4  # total mass v=1
        profiles += 1
    return profiles, cutoffs


def check_exact_example():
    u, v, gamma = F(1, 16), F(1), F(7, 32)
    w, b = F(20, 31), F(10, 31)
    heights = (F(1), F(1, 2))
    lengths = (F(1, 8), F(7, 8))
    profile = (1+b, 1-b/7)
    masses = tuple(t*c for t, c in zip(lengths, profile))
    assert profile == (F(41, 31), F(207, 217))
    assert sum(masses) == v and masses[0] < v-w
    assert F(5, 8) - w + b/16 == 0 and w/16 - b/8 == 0
    assert (1 * F(1, 8) - F(1, 16)**2) > 0  # negative Hessian positive definite
    weighted = prefix_integral(heights, masses, v - w)
    assert weighted == threshold_bound(heights, masses, v - w, F(1, 2))
    variance = sum(t*(c-v)**2 for t, c in zip(lengths, profile))
    d = w*(u+weighted)-2*gamma*variance
    assert d == best_prefix_product(heights, masses, u)-2*gamma*variance
    uniform = best_prefix_product(heights, lengths, u)
    assert (d-u*v)/4 == F(69, 1984)
    assert (uniform-u*v)/4 == F(17, 512) < (d-u*v)/4
    return (d-u*v)/4


if __name__ == "__main__":
    profiles, cutoffs = check_threshold_and_perturbation()
    print(f"{profiles} rational profiles, {cutoffs} prefix identities; sensitivity verified.")
    print(f"Two-level optimal J = {check_exact_example()}, dual and primal agree exactly.")

