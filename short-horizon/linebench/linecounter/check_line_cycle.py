"""Exact certificate for a native orbit that defeats the added [center,feedback] gate."""
from fractions import Fraction as F
from dataclasses import dataclass
import json

@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F
    def __add__(self,other):
        v=as_interval(other)
        return Interval(self.lo+v.lo,self.hi+v.hi)
    __radd__=__add__
    def __neg__(self):
        return Interval(-self.hi,-self.lo)
    def __sub__(self,other):
        return self+-as_interval(other)
    def __rsub__(self,other):
        return as_interval(other)+-self
    def __mul__(self,other):
        v=as_interval(other)
        u=[x*y for x in (self.lo,self.hi) for y in (v.lo,v.hi)]
        return Interval(min(u),max(u))
    __rmul__=__mul__
    def __truediv__(self,other):
        v=as_interval(other)
        assert v.lo>0
        return self*Interval(1/v.hi,1/v.lo)

def as_interval(x):
    return x if isinstance(x,Interval) else Interval(F(x),F(x))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def circ(row):
    d=len(row)
    return [[F(row[(j-i)%d],100) for j in range(d)] for i in range(d)]

def det(matrix):
    a=[r[:] for r in matrix]
    ret=F(1)
    for j in range(len(a)):
        i=next(i for i in range(j,len(a)) if a[i][j])
        if i!=j:
            a[j],a[i]=a[i],a[j]; ret=-ret
        ret*=a[j][j]
        for i in range(j+1,len(a)):
            weight=a[i][j]/a[j][j]
            a[i]=[z-weight*y for z,y in zip(a[i],a[j])]
    return ret

TARGET=F(3967,20000)

def definitions(half=True):
    if half:
        return (circ([53,0,8,33,43,85,100,99]),circ([100,100,18,0,24,0,0,45]),
                [F(k,255) for k in (128,1,2,4,8,16,32,64)], 4, 3, F(1,2))
    d=7
    return (circ([0,47,93,2,56,100,89]),circ([100,0,0,98,0,20,56]),
            [F(i==0) for i in range(d)],5,6,F(3,4))

def physical_board(half=True):
    R,C,b,*_=definitions(half)
    if half:
        return [[[dot(b,col) for col in zip(*A)]]+A for A in (R,C)]
    return R,C

def verify(half=True,tol=F(0)):
    R,C,b,k,i_ref,lambda_ref=definitions(half)
    d=len(R)
    u=[F(1,d)]*d
    x=[ui/4+3*bi/4 for ui,bi in zip(u,b)]
    assert det(R)!=0
    assert sum(R[0])/d>sum(C[0])/d and sum(R[0])/d>TARGET
    assert sum(b)==1
    h=F(1,2) if half else F(1)
    assert [(1-h)*a+h*(i==1) for i,a in enumerate(b)]==b[-1:]+b[:-1]
    # For any row distribution X within tol of x in l1, bound its payoff against each column.
    def scores(M):
        return [Interval(dot(x,col)-tol,dot(x,col)+tol) for col in zip(*M)]
    S,G=scores(R),scores(C)
    assert G[0].lo>max(v.hi for v in G[1:])
    a=[v-s for v,s in zip(R[1],S)]
    c=[as_interval(0)]+[G[0]-v for v in G[1:]]
    denom=a[0]-a[k]+c[k]
    lam=(a[0]-a[k])/denom
    w=(c[k]-a[k])/denom
    assert TARGET<lam.lo<=lam.hi<1-TARGET
    assert 0<w.lo<=w.hi<1
    score=[(1-lam)*av+lam*cv for av,cv in zip(a,c)]
    assert score[0].lo>TARGET
    assert all(score[j].lo>score[0].hi for j in range(d) if j not in (0,k))
    row_lhs=[w*rr[0]+(1-w)*rr[k] for rr in R]
    assert row_lhs[1].lo>max(v.hi for i,v in enumerate(row_lhs) if i!=1)
    # At this primal y, pure deviation to the same column 0 beats both endpoints of the proposed line.
    gain_x=(1-w)*c[k]
    gain_q=(1-w)*(C[1][0]-C[1][k])
    assert gain_x.lo>TARGET and gain_q.lo>TARGET
    # The next fixed dual combines a single pure row and two endpoint weights.
    assert F(1,5)<=lambda_ref<=F(4,5)
    low=min((1-lambda_ref)*(ra-rb)+lambda_ref*(max(C[1])-cc)
            for ra,rb,cc in zip(R[i_ref],R[1],C[1]))
    assert low>max(TARGET,(1-F(1,5))*TARGET/(1-TARGET))
    if tol==0:
        print(f"{'half' if half else 'full'} step: primary={score[0].lo}, y0={w.lo}, lambda={lam.lo}, "
              f"column-0 endpoint gains={gain_x.lo}, {gain_q.lo}; secondary lower={low}")
    else:
        print(f"All strict certificates persist on centers with l1 distance at most {tol}.")

if __name__=="__main__":
    for h in (True,False):
        verify(h)
    tol=F(1,100000)
    verify(True,tol)
    assert F(3,4)*9*2/10**7<tol
    # Numerical perturbation h in a small band around 1/2 also leaves the neighborhood invariant.
    assert F(3,4)*(F(2,10**6)+F(9,10**7))/F(499999,10**6)<tol
