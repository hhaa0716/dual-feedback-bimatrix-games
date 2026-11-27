"""Exact finite checks of the modified LP threshold and anchor transfer, using 2x2 games."""
from fractions import Fraction as F
from itertools import product

r, target, weight = F(1, 5), F(9937, 50000), F(1, 4)
b = target*(1-r)/(1-target)
welfare = 2-target/(1-target)
scale = F(7, 4)/welfare
B = r-scale*b
A = B+weight*(r-scale*target)


def weighted_regret(y, z, p):
    return (1-p)*max(y, z)+p*min(y, z)


def against_columns(matrix, q):
    return tuple(q*matrix[j]+(1-q)*matrix[2+j] for j in range(2))


def main():
    grid = (F(0), F(1,4), F(1,2), F(3,4), F(1))
    matrices = list(product((F(0), F(1)), repeat=4))
    counters = dict(primal=0, dual_pure=0, failed=0, columns=0, anchor_raises=0)
    for R, C in product(matrices, repeat=2):
        for u in grid:
            X, Y = against_columns(R,u), against_columns(C,u)
            regrets = [(max(R[j],R[2+j])-X[j], max(Y)-Y[j]) for j in range(2)]
            for a1,a2 in regrets:
                if weighted_regret(a1,a2,r) <= b:
                    assert weighted_regret(a1,a2,target) <= target
                    counters["dual_pure"] += 1
            if any(weighted_regret(a1,a2,r) <= b for a1,a2 in regrets):
                continue
            assert all(X[j]+Y[j]<welfare for j in range(2))
            for anchor in (*grid, target, 1-target):
                row_anchor = against_columns(R,anchor)
                if min(row_anchor) < target:
                    continue
                for bank in grid:
                    x = weight*anchor+(1-weight)*bank
                    xR, xC = against_columns(R,x), against_columns(C,x)
                    bankR = against_columns(R,bank)
                    corrected = tuple(weight*max(r,scale*row_anchor[j]) +
                                      (1-weight)*scale*bankR[j] for j in range(2))
                    for y in grid:
                        uy = y*xR[0]+(1-y)*xR[1]
                        r1 = max(y*R[i]+(1-y)*R[i+1] for i in (0,2))-uy
                        r2 = max(xC) - y*xC[0] - (1-y)*xC[1]
                        if weighted_regret(r1,r2,r) <= b:
                            assert weighted_regret(r1,r2,target) <= target
                            counters["primal"] += 1
                    for lam in (r,F(1,2),1-r):
                        a = lam/(1-lam)
                        dual = [(1-lam)*(X[j]-xR[j])+lam*(max(xC)-xC[j])
                                for j in range(2)]
                        if min(dual) <= b:
                            continue
                        counters["failed"] += 1
                        for j in range(2):
                            assert (scale*X[j]-corrected[j] + a*scale*(max(xC)-xC[j])
                                    >= r*(1+a)-A-B*a)
                            counters["columns"] += 1
                            counters["anchor_raises"] += (scale*row_anchor[j]<r)
    assert min(counters.values()) > 0, counters
    assert 9*(1-weight)*F(11,100) == F(297,400) < 1
    print(counters)


if __name__ == "__main__":
    main()
