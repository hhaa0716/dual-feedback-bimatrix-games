"""Exact, SciPy-independent certificate of a half-step 03A nonterminating orbit.

The seven physical rows are the barycentric dummy first and six ordinary
rows. Each sum of endpoints below is an outward enclosure by rational arithmetic.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations
import json


@dataclass(frozen=True)
class I:
    a:F
    b:F
    def __add__(self, other):
        other=box(other)
        return I(self.a+other.a,self.b+other.b)
    __radd__=__add__
    def __neg__(self):return I(-self.b,-self.a)
    def __sub__(self,other):return self+-box(other)
    def __rsub__(self,other):return box(other)+-self
    def __mul__(self,other):
        other=box(other)
        v=[a*b for a in (self.a,self.b) for b in (other.a,other.b)]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,other):
        other=box(other)
        assert other.a>0
        return self*I(1/other.b,1/other.a)


def box(x):return x if isinstance(x,I) else I(F(x),F(x))
def circ(x):return [[x[(j-i)%len(x)] for j in range(len(x))] for i in range(len(x))]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def left(x,A):return [dot(x,col) for col in zip(*A)]
def det(A):
    from math import prod
    k=len(A)
    return sum((-1)**sum(p[i]>p[j] for i in range(k) for j in range(i+1,k))
               *prod(A[i][p[i]] for i in range(k)) for p in permutations(range(k)))

s=F(3967,20000)
r=F(1,5)
R=circ([F(a,100) for a in (53,0,20,42,69,99)])
C=circ(list(map(F,[1,1,0,0,0,0])))
u=[F(1,6)]*6
b=[F(k,63) for k in (32,1,2,4,8,16)]
x=[a/4+3*c/4 for a,c in zip(u,b)]


def primary(tol,payerr=F(0)):
    # l1(X-x)<=tol implies every [0,1] expected payoff is within tol;
    # the overestimates give independent coordinate intervals.
    rx=[I(v-tol,v+tol) for v in left(x,R)]
    cx=[I(v-tol-payerr,v+tol+payerr) for v in left(x,C)]
    assert all(cx[0].a>cx[j].b for j in range(1,6))
    a=[R[1][j]-rx[j]+I(-2*payerr,2*payerr) for j in range(6)]
    c=[box(0)]+[cx[0]-cx[j] for j in range(1,6)]
    den=(a[0]-a[4])+(c[4]-c[0])
    lam=(a[0]-a[4])/den
    w=(c[4]-a[4])/den
    assert s<lam.a<=lam.b<1-s
    assert 0<w.a<=w.b<1
    reduced=[(1-lam)*a[j]+lam*c[j] for j in range(6)]
    assert reduced[0].a>s
    assert min(reduced[j].a for j in [1,2,3,5])>reduced[0].b
    row=[w*row[0]+(1-w)*row[4] for row in R]
    gap=row[1].a-max(z.b for i,z in enumerate(row) if i!=1)
    assert (1-max(b))*gap>2*payerr
    # By the definitions of lambda and w: reduced[0]=reduced[4] and
    # w*a[0]+(1-w)*a[4]=w*c[0]+(1-w)*c[4].
    # This certifies a primal/dual optimum, and strict BR exposes row 1
    # for every optimal dual solution, including on the physical board.
    return lam,w,reduced[0]


def main():
    assert sum(b)==1 and min(b)>0
    print("det of R:",det(R))
    assert det(R)!=0
    rv=sum(R[0])/6
    cv=sum(C[0])/6
    assert rv>cv and rv>s
    assert left(u,R)==[rv]*6
    assert left(u,C)==[cv]*6
    # For the supplemental cycle-readout test, six successive feedbacks
    # visit each ordinary row and the six strict best columns visit every
    # column. Checking their separate uniform averages costs no LP.
    physical_R=[left(b,R),*R]
    physical_C=[left(b,C),*C]
    avg_feedback=[F(0),*u]
    assert max(dot(row,u) for row in physical_R)==dot(left(avg_feedback,physical_R),u)
    assert max(left(avg_feedback,physical_C))==dot(left(avg_feedback,physical_C),u)
    assert [(v+int(i==1))/2 for i,v in enumerate(b)]==b[-1:]+b[:-1]
    lam,w,value=primary(F(0))
    print("ideal primary:",lam.a,w.a,value.a)
    tol=F(1,10000)
    primary(tol)
    # One branch, any simplex rounding with coordinate error <=1/D;
    # under the extra dummy row the projection is stochastic.  The error
    # from projected b contracts by 1-h, plus 2|h-1/2| and 7/D.
    # The center error is at most 3/4 of this.  An extra coarse margin
    # allows any h in [.49999,.50001], with D>=10^7.
    hmin=F(49999,100000)
    assert F(3,4)*(F(2,100000)+F(7,10**7))/hmin<tol
    assert F(3,4)*F(7,1000000)/F(1,2)<tol
    # The board need not retain its exact circulant form or affine dummy
    # identity. Allow arbitrary normalized perturbations in both tables.
    delta=F(1,10**7)
    assert rv-delta>max(cv+delta,s)
    # The inverse is circulant and the sum of absolute entries in each row
    # is 100. An optimal perturbed security strategy X, projected onto
    # the original base board, has w=(X-u)R >= -2*delta in each coordinate
    # and sum(w)=0. Thus ||w||_1<=20*delta and ||X-u||_1<=2000*delta.
    inverse_row=[(-1)**j*det([[R[a][k] for k in range(1,6)]
                              for a in range(6) if a!=j])/det(R) for j in range(6)]
    assert sum(map(abs,inverse_row))==100
    anchor_error=F(1,4)*20*delta*100
    assert anchor_error+F(3,4)*(F(2,100000)+F(7,10**7))/hmin<tol
    assert anchor_error+F(3,4)*F(7,1000000)/F(1,2)<tol
    primary(tol,delta)
    # Secondary and pure tests at feedback e_1 are defeated together by
    # a single dual witness (deviation row 2) at either endpoint weight.
    ref_lam=F(19,44)
    a=[R[2][j]-R[1][j] for j in range(6)]
    c=[max(C[1])-C[1][j] for j in range(6)]
    lower=min((1-ref_lam)*a[j]+ref_lam*c[j] for j in range(6))
    assert r<=ref_lam<=1-r and s<=ref_lam<=1-s and lower-2*delta>max(s,s*(1-r)/(1-s))
    print("universal witness lower at pure feedback:",lower)
    print("invariant primary center radius (l1):",tol)
    print("branch: K=1; 0.49999<=h<=0.50001, D>=10^7; for h=1/2 also D>=10^6")
    print("all optimal LP choices fail both further gates; no cap suffices")
    print("entrywise perturbation radius for both matrices:",delta)

if __name__=="__main__":main()
