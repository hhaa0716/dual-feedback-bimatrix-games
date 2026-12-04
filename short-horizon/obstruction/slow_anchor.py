"""Exact LP witnesses and certified crossing times for the slow three-action game."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path


R = ((Q(201, 1000),) * 3,
     (Q(1), Q(18, 100), Q(1, 2)),
     (Q(99, 100), Q(17, 100), Q(1)))
C = ((Q(1), Q(18, 100), Q(0)),
     (Q(3, 5), Q(3, 5), Q(1)),
     (Q(0), Q(1, 10), Q(0)))
S = Q(3967, 20000)
REF = Q(1, 5)
B = S * (1 - REF) / (1 - S)
W = 1 - 2*S/(1-R[0][0])


def weighted(s, u, v):
    return (1-s)*max(u, v)+s*min(u, v)


def dot(x, y):
    return sum(a*b for a, b in zip(x,y))


def validate_lp_witnesses():
    """All variable expressions checked at both endpoints are affine on this interval."""
    v=R[0][0]
    assert max(row[1] for row in R[1:])<v and v>S>max(C[2])
    # All six pure actions are exposed by a pure opponent; no pure Nash pair.
    row_best=[max(range(3),key=lambda i:R[i][j]) for j in range(3)]
    col_best=[max(range(3),key=lambda j:C[i][j]) for i in range(3)]
    assert sorted(row_best)==sorted(col_best)==[0,1,2]
    for i in range(3):
        assert col_best.count(i)==1 and C[i].count(max(C[i]))==1
        assert row_best[col_best[i]]!=i
    for j in range(3):
        assert sum(R[i][j]==R[row_best[j]][j] for i in range(3))==1
    # Pseudo-pure dual: row 2 and average first LP weight 1/2.
    assert S<Q(1,2)<1-S
    t=(Q(82,100)-R[1][1]+v)/(2*Q(82,100))
    y=(t,1-t,Q(0))
    assert y[0]>0 and y[1]>0
    rowpay=[dot(row,y) for row in R]
    assert rowpay[1]>max(rowpay[0],rowpay[2])
    for w in (Q(0),Q(5,9)):
        x=(1-w,w,Q(0))
        colpay=[dot(x, col) for col in zip(*C)]
        assert colpay[0]>max(colpay[1:])
        gain=[rij-dot(x,col) for rij,col in zip(R[1],zip(*R))]
        diff=[colpay[0]-c for c in colpay]
        expected=(1-w)*(1-v)/2
        assert dot(gain,y)==dot(diff,y)==expected
        dual=[(g+d)/2 for g,d in zip(gain,diff)]
        assert dual[0]==dual[1]==expected<=dual[2]
    assert Q(1,2)<W<Q(5,9)
    # At pure row 2 all pairs exceed the target and a common reference-LP dual works.
    eta=Q(11,20)
    assert REF<eta<1-REF
    pure=[];ref=[]
    for j in range(3):
        u=max(row[j] for row in R)-R[1][j]
        v=max(C[1])-C[1][j]
        pure.append(weighted(S,u,v))
        ref.append((1-eta)*(R[2][j]-R[1][j])+eta*v)
    assert min(pure)>S and min(ref)==Q(431,2000)>B
    return {"threshold_w":str(W),"primal_y_H":str(t),
            "pure_scores":list(map(str,pure)),"reference_scores":list(map(str,ref)),"b":str(B)}


class FixedIntervals:
    """Directed rounding at fixed precision; all intervals are nonnegative."""
    scale=10**60

    def bounds(self, q):
        return q.numerator*self.scale//q.denominator, -((-q.numerator*self.scale)//q.denominator)

    def mul(self, a, b):
        return a[0]*b[0]//self.scale, -((-a[1]*b[1])//self.scale)

    def power(self,q,n):
        result=(self.scale,self.scale)
        factor=self.bounds(q)
        while n:
            if n%2: result=self.mul(result,factor)
            factor=self.mul(factor,factor)
            n//=2
        return result

    def mass(self,k,h,t,ratio):
        lo=hi=0
        for j in range(k):
            a,b=self.power(1-h*ratio**(-j),t)
            lo+=self.scale-b
            hi+=self.scale-a
        return Q(3*lo,4*k*self.scale),Q(3*hi,4*k*self.scale)


def crossing(k,h,ratio=Q(64)):
    f=FixedIntervals()
    low,high=0,1
    while f.mass(k,h,high,ratio)[0]<W:
        high*=2
    while high-low>1:
        mid=(low+high)//2
        a,b=f.mass(k,h,mid,ratio)
        if b<W: low=mid
        elif a>=W: high=mid
        else: raise AssertionError("Increase interval precision")
    prev=f.mass(k,h,low,ratio)[1]
    now=f.mass(k,h,high,ratio)
    assert prev<W<=now[0]
    # This denominator suffices for every face-preserving rounding with slotwise error <=1/D.
    # Accumulated branch-coordinate error after t updates is <=t/D.
    delta=min(W-prev,now[0]-W,Q(5,9)-now[1])
    d=None if delta<=0 else (Q(3*high,4)/delta).__ceil__()+1
    return {"K":k,"h":str(h),"ratio":str(ratio),"failed_rounds":high,
            "first_successful_round":high+1 if now[1]<=Q(5,9) else None,
            "LP_calls_at_first_success":2*high+3 if now[1]<=Q(5,9) else None,
            "sufficient_grid_denominator_for_same_count":d}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    info={"LP":validate_lp_witnesses(),
          "runs":[crossing(k,h) for h in (Q(1),Q(1,2),Q(1,4)) for k in (1,2,3,4,5,6,8)]}
    report=json.dumps(info,indent=2)+"\n"
    if args.out: args.out.write_text(report,encoding="utf8")
    else: print(report,end="")
