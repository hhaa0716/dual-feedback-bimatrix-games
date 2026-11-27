"""Exact checks for quadratic growth and stability in the two-level model."""
from fractions import Fraction as F
from itertools import combinations

from verify_kernel_cone import prefix_integral


U = F(1, 16)
V = F(1)
LO = U
HI = F(2)
GAMMA = F(7, 32)
GROWTH = 2*GAMMA*U*V / (U*V + 2*GAMMA*(V-LO)*(HI-V))


def value(kernel, w, b):
    # First layer of length 1/8 has density 1+b, second has density 1-b/7.
    first_mass = (1+b)/8
    a = prefix_integral(kernel, (first_mass, 1-first_mass), 1-w)
    return w*(U+a)-2*GAMMA*b*b/7


def stationary_pair(kernel):
    high, low = kernel
    gap = high-low
    denom = 2*low-gap*gap/8
    assert denom > 0
    # On the low threshold branch the dual upper bound is a concave quadratic.
    w = (U+low+gap/8)/denom
    b = gap*w
    assert 0 <= w <= 1 and LO <= 1+b <= HI and LO <= 1-b/7 <= HI
    assert (1+b)/8 <= 1-w  # active threshold is low
    return w, b


def run():
    kernels = [(1+F(j, 100), F(1, 2)+F(j, 250)) for j in range(-10, 11)]
    n_growth = n_stability = 0
    opts = {}
    for kernel in kernels:
        ws, bs = stationary_pair(kernel)
        ds = value(kernel, ws, bs)
        opts[kernel] = ws, bs
        for wi in range(21):
            w = F(wi, 20)
            for bi in range(-15, 17):
                b = F(bi, 16)
                diff = ds - value(kernel, w, b)
                ratio = w/ws
                assert diff >= 2*GAMMA*(b-ratio*bs)**2/7 + ds*(1-ratio)**2
                assert diff >= GROWTH*(b-bs)**2/7
                n_growth += 1
    for k1, k2 in combinations(kernels, 2):
        w1, b1 = opts[k1]
        w2, b2 = opts[k2]
        error = max(abs(a-b) for a, b in zip(k1, k2))
        sqdist = (w1-w2)**2+(b1-b2)**2/7
        assert min(GROWTH, U/V)**2*sqdist <= 8*V**2*error**2
        n_stability += 1
    print(f"{n_growth} rational near-optimality checks and {n_stability} kernel pairs passed.")


if __name__ == "__main__":
    run()
