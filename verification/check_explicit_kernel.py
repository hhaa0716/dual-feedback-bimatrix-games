"""Direct rational integration of the nonconstant optimizer in the text."""
from fractions import Fraction as F

gamma, v, z = F(1, 5), F(1), F(1, 6)
u, p, a = F(118, 333), z / (1 - z), (1 - z)**2
L = 2 - 2*z + 2*z*z
dL = -2 + 4*z
G = (1-z)**2 - z**3*(2-3*z)/(12*gamma)
dG = -2*(1-z) - z*z*(1-2*z)/(2*gamma)
assert L - 2*dL*G/dG == 1-u/v
w = v*dL/dG
slope = w/(4*gamma)
tail = v - slope*z*z
intercept = tail - slope*a
# On [0,p] the optimizer is intercept + slope*h; on [p,1] it is tail.
H1 = 1 - 1/(1+p)
H2 = (1-1/(1+p)**3)/3
mass = intercept*p + slope*H1
weighted = intercept*H1 + slope*H2
second = intercept**2*p + 2*intercept*slope*H1 + slope**2*H2 + tail**2*(1-p)
assert mass + tail*(1-p) == v
assert v - mass == w
assert w == F(144, 185) and p == F(1, 5)
assert tail == F(36, 37) and intercept+slope == F(47, 37)
primal = (u + weighted)*(v-mass) - 2*gamma*(second-v**2)
dual = v**2*(L-(1-u/v))**2/(4*G)
assert primal == dual
assert (primal - u*v)/4 == F(1991, 123210)
print('u =',u, 'v =',v, 'p =',p, 'w =',w, 'J =',(primal-u*v)/4)


# Check endpoints, the stationary point and equality to an exact rational
# threshold for the constant-kernel reduction (including a zero kernel).
for H, u, v, expected in [
    (F(0), F(1), F(1), F(0)),
    (F(2), F(3), F(1), F(0)),
    (F(2), F(2), F(1), F(0)),
    (F(2), F(1), F(1), F(1, 32)),
    (F(1, 2), F(1, 4), F(3), F(25, 128)),
]:
    candidates = [F(0), v]
    if H > 0:
        critical = (H * v - u) / (2 * H)
        if 0 < critical < v:
            candidates.append(critical)
    value = max((u + H*q)*(v-q) - u*v for q in candidates) / 4
    assert value == expected
    assert not value >= expected + F(1, 10**15)
print("5 constant-kernel tests including equality, zero kernel and p=0 passed.")
