"""Exact arithmetic examples for the interval-average kernel bounds (M1) and (M2)."""
from fractions import Fraction as F


def primitive(x):
    return x - x*x/4


def constant_profile_value(u, p):
    return ((u + primitive(p))*(1-p) - u)/4


def step_value(u, nodes):
    best = F(0)
    for a, b in zip(nodes, nodes[1:]):
        height = (primitive(b)-primitive(a))/(b-a)
        intercept = u + primitive(a)-height*a
        center = (height-intercept)/(2*height)
        p = min(b, max(a, center))
        best = max(best, ((intercept+height*p)*(1-p)-u)/4)
    return best


def check_mesh(nodes):
    cells = len(nodes)-1
    intersections = [(max(a,F(1,8)), min(b,F(1,4))) for a,b in zip(nodes,nodes[1:])]
    a,b = max(intersections, key=lambda t:t[1]-t[0])
    width = b-a
    assert width >= F(1,8*cells)
    center = (a+b)/2
    u = (1-center)*(1-center/2)-primitive(center)
    exact = constant_profile_value(u,center)
    deficit = exact-step_value(u,nodes)
    assert F(3,65536*cells*cells) <= 3*width**2/1024 <= deficit
    # On a linear kernel |I| osc_I h=|I|^2/2, v=M=1 and ell=1/4.
    largest_cell = max(b-a for a,b in zip(nodes,nodes[1:]))
    assert deficit <= F(7,32)*largest_cell**2
    return deficit


if __name__ == '__main__':
    for cells in (1,2,3,4,7,8,15,16,31,32,64):
        grid = [F(i,cells) for i in range(cells+1)]
        uniform = check_mesh(grid)
        quadratic = check_mesh([x*x for x in grid])
        print(f'L={cells:2d}: L^2 times the exact deficits '
              f'{float(cells*cells*uniform):.8f}, {float(cells*cells*quadratic):.8f}')
    print('22 exact step optimizations and the common-partition sharpness bounds passed.')
