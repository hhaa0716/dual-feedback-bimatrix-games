"""Exact row-hull obstruction and the reference-LP midpoint certificate."""
from fractions import Fraction as Q
import json


def row(*x):
    return tuple(map(Q,x))


R = (row('.201','.201','.201','.201'),
     row(1,'.2009','.2009','.60'),
     row('.999','.2008','.2008',1),
     row(0,'.42',0,'.10'),
     row(0,0,0,0))
C = (row(1,0,0,0),
     row('.35',0,0,1),
     row(0,'.205',0,0),
     row(1,0,0,0),
     row(0,0,0,0))
S = Q(3967,20000)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mix(a,b,t):
    return tuple((1-t)*x+t*y for x,y in zip(a,b))


def regrets(x,y):
    rp=[dot(r,y) for r in R]
    cp=[dot(x,c) for c in zip(*C)]
    return max(rp)-dot(x,rp),max(cp)-dot(cp,y)


def check():
    er=[tuple(Q(i==j) for i in range(5)) for j in range(5)]
    ec=[tuple(Q(i==j) for i in range(4)) for j in range(4)]
    assert all(R[0][2]>r[2] for r in R[1:]) and min(R[0])==Q('.201')
    assert all(min(r)>=0 and max(r)>0 for r in C[:-1]) and not any(C[-1])
    pure=min(max(regrets(x,y)) for x in er for y in ec)
    unif=regrets((Q(1,5),)*5,(Q(1,4),)*4)
    assert pure>S and max(unif)>S
    # One certificate excludes every column strategy, at every z on the segment.
    weight=Q(17,50)
    values=[]
    for z in (Q(0),Q(20,33),Q(1)):
        x=mix(er[0],er[1],z)
        cp=[dot(x,c) for c in zip(*C)]
        scores=[(1-weight)*(R[2][j]-dot(x,col))+weight*(max(cp)-cp[j])
                for j,col in enumerate(zip(*R))]
        values.extend(scores)
    assert min(values)==Q(1699241,8250000)>S
    # Verify the affine signs and positive-affine-ratio bounds at the two ends.
    for z in (Q(0),Q(3,8)):
        x=mix(er[0],er[1],z)
        a=Q('.7991')*(1-z)
        d=1-Q('.65')*z
        g=Q('.799')*(1-z)
        ell=g/(a+d)
        lam=a/(a+d)
        val=ell*d
        assert (1-Q('1.65')*z)>0 and S<lam<1-S and 0<ell<Q(1,2)
        assert Q('.7991')*(1-Q('1.65')*z)-Q('.40')*d>0
        cp=[dot(x,c) for c in zip(*C)]
        sc=[(1-lam)*(R[1][j]-dot(x,col))+lam*(cp[0]-cp[j])
            for j,col in enumerate(zip(*R))]
        assert sc[0]==sc[1]==sc[2]==val<sc[3]
        for lc in (1,2):
            y=mix(ec[0],ec[lc],ell)
            assert regrets(x,y)==(val,val) and val>S
            assert dot(R[1],y)>max(dot(r,y) for i,r in enumerate(R) if i!=1)
    # At B, the reference LP has a unique primal and unique physical feedback.
    ref_weight=Q(401,1051)
    ref_y=mix(ec[3],ec[0],Q(400,1051))
    ref_value=Q(260,1051)
    assert Q(1,5)<ref_weight<1-Q(1,5)
    sc=[(1-ref_weight)*(a-b)+ref_weight*(1-c) for a,b,c in zip(R[2],R[1],C[1])]
    assert sc[0]==sc[3]==ref_value<min(sc[1:3])
    assert ref_value>max(S,S*(1-Q(1,5))/(1-S))
    assert regrets(er[1],ref_y)==(ref_value,ref_value)
    assert dot(R[2],ref_y)>max(dot(r,ref_y) for i,r in enumerate(R) if i!=2)
    repair=regrets(mix(er[1],er[2],Q(1,2)),ref_y)
    assert repair==(Q(130,1051),)*2 and max(repair)<S
    return dict(row_hull_global_lower=str(min(values)),pure_min_max_regret=str(pure),
                uniform_regrets=list(map(str,unif)),reference_value=str(ref_value),
                midpoint_regrets=list(map(str,repair)))


def failed_rounds(k):
    den=10**60
    def mul(x,y):
        return x[0]*y[0]//den,(x[1]*y[1]+den-1)//den
    def mass(t):
        lo=hi=0
        for i in range(k):
            m=2*64**i
            v=((m-1)*den//m,((m-1)*den+m-1)//m)
            acc=(den,den)
            n=t
            while n:
                if n&1:
                    acc=mul(acc,v)
                v=mul(v,v)
                n//=2
            lo+=den-acc[1]
            hi+=den-acc[0]
        return Q(3*lo,4*k*den),Q(3*hi,4*k*den)
    low,high=0,1
    while mass(high)[1]<=Q(3,8):
        low,high=high,2*high
    while high-low>1:
        mid=(low+high)//2
        if mass(mid)[1]<=Q(3,8):
            low=mid
        else:
            high=mid
    assert mass(low)[1]<=Q(3,8)<mass(high)[0]
    return high


if __name__=='__main__':
    out=check()
    out['certified_failed_rounds_h_half_exact']={k:failed_rounds(k) for k in (1,2,3,4,5,6,8,10)}
    print(json.dumps(out,indent=2))
