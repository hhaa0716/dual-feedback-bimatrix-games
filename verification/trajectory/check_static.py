"""Exact primal/dual and polygon certificates for the 3-by-5 first-round family."""

from fractions import Fraction as F
from itertools import product


R = F(1,5)
E1, E2, E3 = (1,0,0), (0,1,0), (0,0,1)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def vertices(eta, beta):
    return [(0,0), (1,0), (0,1), (1-beta/(1-eta),1), (1,1-beta/eta)]


def build(s, eta, beta, extra):
    b = s*(1-R)/(1-s)
    assert 0 < s < R <= eta <= 1-R and b < beta < R
    d = (R-beta)/2
    rows = [(x,y,h,c) for (x,y),(h,c) in zip(vertices(eta,beta),
            [(0,0),(1-d,1),(1,0),(1,0),(1,0)])]
    if extra:
        rows.append((s/(1-s),0,1,0))
    cols = [((F(1,4),x,h),(c,y,0)) for x,y,h,c in rows]
    assert all(0 <= v <= 1 for col in cols for vec in col for v in vec)
    return cols


def saddle(cols, row, q, primal, weight, p, value):
    # A row-player certificate for the full LP; use the same row at both
    # endpoint weights, with the indicated mean weight.
    cmax = max(dot(row,c) for _,c in cols)
    assert p <= weight <= 1-p
    assert min((1-weight)*(dot(q,r)-dot(row,r))+weight*(cmax-dot(row,c))
               for r,c in cols) == value
    # A primal column certificate against all 2m constraints.
    assert sum(primal) == 1 and min(primal) >= 0
    assert max(sum(y*((1-w)*(r[i]-dot(row,r))+w*(cmax-dot(row,c)))
                   for y,(r,c) in zip(primal,cols))
               for i,w in product(range(3),(p,1-p))) == value


def check(s, eta, beta, extra):
    cols = build(s,eta,beta,extra)
    n = len(cols)
    assert n == 5+int(extra)
    assert cols[0][0] == (F(1,4),0,0) and all(r[0] == F(1,4) for r,_ in cols)
    assert all(c[2] == 0 for _,c in cols)       # safety values 1/4 and 0
    primal = [F(3,8),F(5,8)] + [0]*(n-2)
    saddle(cols,E1,E2,primal,F(1,2),s,F(3,8))
    payoff = [sum(y*r[i] for y,(r,_) in zip(primal,cols)) for i in range(3)]
    assert payoff[1] > max(payoff[0],payoff[2])
    # At E2 these two dual scores bind at weight 1/2 with strictly opposite slopes.
    assert [(r[1]-r[0],1-c[0]) for r,c in cols[:2]] == [(F(-1,4),1),(F(3,4),0)]
    assert max(c[1] for _,c in cols) == 1
    for r,c in cols:
        u, v = max(r)-r[1], 1-c[1]
        assert max((1-s)*u+s*v, s*u+(1-s)*v) > s
    primal = [0,0,0,1-eta,eta] + [0]*int(extra)
    saddle(cols,E2,E3,primal,eta,R,beta)
    # A and B force the indicated mean weight. Attainment on A also forces E3.
    ra, ca = cols[3]
    rb, cb = cols[4]
    assert ra[2] == 1 > max(ra[:2])
    assert ra[1] == 1-beta/(1-eta) and ca[1] == 1
    assert rb[1] == 1 and cb[1] == 1-beta/eta
    observed = [(r[1],c[1]) for r,c in cols]
    assert observed[:5] == vertices(eta,beta) and len(set(observed[:5])) == 5
    assert all((1-eta)*x+eta*y <= 1-beta for x,y in observed)
    if extra:
        assert observed[-1] == (s/(1-s),0)
    return observed


def main():
    runs = objectives = 0
    for s in (F(1,10),F(19,100),F(19853,100000),F(199,1000)):
        b = s*(1-R)/(1-s)
        for eta in (R,F(1,4),F(3,7),F(1,2),F(2,3),1-R):
            for j in (1,4,16):
                beta = b+(R-b)/2**j
                observed = check(s,eta,beta,False)
                check(s,eta,beta,True)
                limit = vertices(eta,b)
                for direction in product(range(-3,4),repeat=2):
                    defect = max(dot(direction,v) for v in limit)-max(dot(direction,v) for v in observed)
                    assert 0 <= defect <= max(map(abs,direction))*(beta-b)/R
                    objectives += 1
                runs += 1
    print(f'{runs} five-column polygons and {runs} six-column tail embeddings certified; '
          f'{objectives} support comparisons on the five-column games.')


if __name__ == "__main__":
    main()
