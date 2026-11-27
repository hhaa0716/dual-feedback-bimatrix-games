"""Rational arithmetic for the two-moment general-input theorem."""
from fractions import Fraction as F


def check():
    r, delta = F(1,5), F(1,5000)
    s = r-delta
    b = s*(1-r)/(1-s)
    c = F(7,4)/(2-s/(1-s))
    A, B = 7*delta/4, 10*delta/7
    assert r-c*b == 10*delta/(7+15*delta)
    assert r-c*s == delta*(33+35*delta)/(4*(7+15*delta))
    assert r-c*b<=B and r-c*b+(r-c*s)/4<=A and 0<B<r
    k = 3 * 2**56
    theta = F(1,2**30)+F(1,64**20)
    overhead = F(360,2**30)+F(450,64**20)+F(16600,k)+F(600,2**25)
    e = overhead+6*F(1,2**24)+(12*A+24*B)*theta
    assert e < F(1,40000)
    assert F(-27630112,2**40) < F(-1,40000)
    print("target",s,"delta",delta,"cutoff",b,"scale",c)
    print("costs",A,B,"positive numeric headroom",F(1,40000)-e)
    print("upper numerical overhead",float(e))
    inferior = F(29999,150000)
    def corrected_defect(goal, epsilon):
        cutoff = goal*(1-r)/(1-goal)
        scale = F(7,4)/(2-goal/(1-goal))
        return scale*epsilon+5*(r-scale*cutoff)+(r-scale*goal)/4
    original_gap_budget = 6*corrected_defect(inferior,F(1,2**24))+overhead
    assert original_gap_budget < F(317,10**6) < F(1,3000)
    assert corrected_defect(r-F(1,10**9),F(1,2**25)) < F(1,2**24)
    print("Source-only corollaries verified. Budget at",inferior,"is",original_gap_budget)


if __name__ == "__main__":
    check()
