"""Exact one-parameter regret feasibility used to check the three-action witness."""
from fractions import Fraction as Q

from slow_anchor import R,C,S,W,validate_lp_witnesses,dot


def interval_on_segment(R,C,x0,x1,y,target):
    def violations(x):
        a=[dot(row,y) for row in R]
        b=[dot(x,col) for col in zip(*C)]
        row=dot(x,a)
        col=dot(y,b)
        return [max(a)-row-target]+[bj-col-target for bj in b]
    lo,hi=Q(0),Q(1)
    for f0,f1 in zip(violations(x0),violations(x1)):
        slope=f1-f0
        if slope>0: hi=min(hi,-f0/slope)
        elif slope<0: lo=max(lo,-f0/slope)
        elif f0>0: return None
    return (lo,hi) if lo<=hi else None


if __name__=="__main__":
    witness=validate_lp_witnesses()
    t=Q(witness["primal_y_H"])
    y=(t,1-t,0); x0=(1,0,0); x1=(0,1,0)
    interval=interval_on_segment(R,C,x0,x1,y,S)
    assert interval and interval[0]==W
    x=(1-W,W,0)
    p=[dot(row,y) for row in R]; c=[dot(x,col) for col in zip(*C)]
    assert max(p)-dot(x,p)==max(c)-dot(y,c)==S
    print("Interval:",[str(a) for a in interval])
    print("Certified row strategy:",list(map(str,x)))
    print("Certified column strategy:",list(map(str,y)))
    print("Both regrets:",S)
