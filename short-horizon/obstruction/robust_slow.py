"""Exact checks for 4-by-4 and 5-by-4 slow instances, including simple prechecks."""
from fractions import Fraction as Q
import json
from pathlib import Path
from slow_anchor import S,REF,B,W,FixedIntervals,dot,crossing
from segment import interval_on_segment

def row(*a): return tuple(map(Q,a))
R=(row('.201','.201','.201','.201'),row(1,'.2009','.2009','.53'),
   row('.99',0,0,1),row('.995',0,0,'.995'))
C=(row(1,'.2009','.2009',0),row('.5','.5','.5',1),
   row(0,'.35',0,0),row(0,0,'.35',0))

def regrets(M,N,x,y):
    rp=[dot(r,y) for r in M]; cp=[dot(x,c) for c in zip(*N)]
    return max(rp)-dot(x,rp), max(cp)-dot(y,cp)

def check(extended=True):
    A=R+(row(0,'.22',0,'.10'),) if extended else R
    D=C+(row(1,'.2009','.2009',0),) if extended else C
    m=len(A);n=len(A[0])
    e=[tuple(Q(i==j) for j in range(m)) for i in range(m)]
    c=[tuple(Q(i==j) for j in range(n)) for i in range(n)]
    # All pure strategies have some unique best-reply witness.
    witnesses=[c[2],c[0],c[3],row('.75',0,0,'.25')]
    if extended: witnesses.append(c[1])
    for i,y in enumerate(witnesses):
        p=[dot(r,y) for r in A]
        assert p[i]>max(p[:i]+p[i+1:])
    for j,i in enumerate((0,2,3,1)):
        assert D[i][j]>max(D[i][:j]+D[i][j+1:])
    pairs=[max(regrets(A,D,x,y)) for x in e for y in c]
    assert min(pairs)==Q('.201')>S
    uniform=regrets(A,D,(Q(1,m),)*m,(Q(1,n),)*n)
    if extended: assert uniform[1]==Q(9991,50000)>S
    # Security strategies: e1 on the row side; both guard rows equally
    # weighted are the unique minimizer in C (check the two L columns).
    assert max(r[2] for r in A[1:])<A[0][2]==min(A[0])==Q('.201')
    cg=row(0,0,'.5','.5')+((0,) if extended else ());lg=row(0,'.5','.5',0)
    assert min(dot(r,lg) for r in D)==max(dot(cg,col) for col in zip(*D))==Q('.175')
    assert all(dot(D[i],lg)>Q('.175') for i in range(m) if i not in (2,3))
    # Any optimal minimizing column y in R has y_H+y_B <= 1/3291.
    admissible=(R[0][1]-R[1][1])/(min(R[1][0],R[1][3])-R[1][1])
    assert admissible==Q(1,3291)
    assert min(R[0])-admissible>S
    # Endpoint guards for each affine inequality on [0,53/103].
    stop_domain=Q(53,103);th=Q(3996,7991)
    assert W<stop_domain
    for t1 in (0,1-th):
        y=(th,t1,1-th-t1,0)
        rp=[dot(r,y) for r in A]
        assert rp[1]>max(rp[:1]+rp[2:])
        for w in (Q(0),stop_domain):
            x=(1-w,w)+(0,)*(m-2)
            cp=[dot(x,col) for col in zip(*D)]
            assert cp[0]>max(cp[1:])
            pval=(1-w)*(1-Q('.201'))/2
            assert regrets(A,D,x,y)==(pval,pval)
            dual=[(A[1][j]-dot(x,col)+cp[0]-cp[j])/2 for j,col in enumerate(zip(*A))]
            assert min(dual)==max(dual[:3])==pval
            if w==0: assert dual[-1]>pval
        segment=interval_on_segment(A,D,e[0],e[1],y,S)
        assert segment and segment[0]==W
        assert regrets(A,D,(1-W,W)+(0,)*(m-2),y)==(S,S)
    eta=Q(23,40)
    assert REF<eta<1-REF
    second=[(1-eta)*(A[2][j]-A[1][j])+eta*(1-D[1][j]) for j in range(n)]
    assert min(second)==Q(799,4000)>B
    times=[]
    for k in (2,3,4,5,6,8):
        data=crossing(k,Q(1,2))
        t=data["failed_rounds"]
        f=FixedIntervals()
        wlo,whi=f.mass(k,Q(1,2),t,Q(64))
        prev=f.mass(k,Q(1,2),t-1,Q(64))[1]
        assert prev<W<wlo<=whi<stop_domain
        d=(Q(3*t,4)/min(W-prev,wlo-W,stop_domain-whi)).__ceil__()+1
        times.append((k,t,d))
    return {"uniform_regrets":list(map(str,uniform)),"smallest_pure_max_regret":str(min(pairs)),"security_complement_mass_bound":str(admissible),
            "certified_LP_region":[0,str(stop_domain)],"primal_H":str(th),"trigger":str(W),
            "line_gate_interval":list(map(str,segment)),"second_LP_lower_bounds":list(map(str,second)),
            "half_step_K_failed_rounds_sufficient_denom":times}

if __name__=="__main__":
    print(json.dumps({"4_by_4":check(False),"5_by_4":check(True)},indent=2))
