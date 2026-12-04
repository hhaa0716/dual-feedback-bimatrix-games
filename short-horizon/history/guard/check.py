"""Fraction-only audit of persistent failure and the two-secondary-output repair."""
from fractions import Fraction as F
import json
from pathlib import Path

N = 8
TARGET = F(3967, 20000)
TOL = F(1, 100000)

def dot(x,y):
    assert len(x) == len(y)
    return sum(a*b for a,b in zip(x,y))

def game():
    r = [58, 0, 12, 30, 47, 72, 100, 95]
    c = [86, 100, 7, 0, 11, 0, 0, 43]
    d = [F(j,255) for j in (128,1,2,4,8,16,32,64)]
    anchor, guard = F(21,100), F(72,100)
    row = [[F(r[(j-i)%N],100) for j in range(N)]+[F(1),F(0)] for i in range(N)]
    col = [[F(c[(j-i)%N],100) for j in range(N)]+[guard,F(0)] for i in range(N)]
    def physical(ordinary, special):
        seed = [dot(d,j) for j in zip(*ordinary)]
        return [seed]+ordinary+[special,[F(0)]*(N+2)]
    R=physical(row,[anchor]*(N+2))
    R[0][8]=F(4,5)
    return (R, physical(col,[F(1)]*N+[F(0),F(0)]), d)

def basis(size,index):
    return [F(i==index) for i in range(size)]

def mix(x,y,w):
    assert 0<=w<=1 and len(x)==len(y)
    return [w*a+(1-w)*b for a,b in zip(x,y)]

def regrets(R,C,x,y):
    assert len(x)==len(R) and len(y)==len(R[0])
    for p in (x,y):
        assert sum(p)==1 and min(p)>=0
    a,b=[dot(r,y) for r in R],[dot(x,c) for c in zip(*C)]
    return max(a)-dot(x,a),max(b)-dot(y,b)

def check():
    R,C,d=game()
    rows,cols=len(R),len(R[0])
    assert (rows,cols)==(11,10)
    A,Z,Fcol,H=9,10,8,9
    assert min(R[A])==F(21,100)>TARGET and max(C[Z])==0
    assert all(max(C[i])>0 and min(C[i])>=0 for i in range(rows) if i!=Z)
    assert all(R[i][H]==0 for i in range(rows) if i!=A)
    assert all(R[A][j]==F(21,100) for j in range(cols))
    assert [(di+(i==1))/2 for i,di in enumerate(d)]==d[-1:]+d[:-1]
    pure_min=min(max(regrets(R,C,basis(rows,i),basis(cols,j)))
                 for i in range(rows) for j in range(cols))
    assert pure_min==F(1,5)>TARGET and F(1,5)-TARGET==F(33,20000)
    assert regrets(R,C,basis(rows,0),basis(cols,Fcol))==(F(1,5),0)
    uniform_pair=regrets(R,C,[F(1,rows)]*rows,[F(1,cols)]*cols)
    assert uniform_pair==(F(419,5500),F(2809,11000))
    assert regrets(R,C,basis(rows,0),mix(basis(cols,6),basis(cols,Fcol),F(1,4)))==(
        F(9841,51000),F(1863,17000))
    # Projection of any mass on physical row zero preserves all C payoffs,
    # all ordinary R payoffs, and the H payoff. On F it overestimates R by x0/5.
    assert [dot(d,col)-v for col,v in zip(zip(*R[1:9]),R[0])]==[
        F(j==Fcol,5) for j in range(cols)]
    assert all(dot(d,col)==v for col,v in zip(zip(*C[1:9]),C[0]))
    q,ys,ys_ref=[],[],[]
    for t in range(N):
        select,alt=(t+1)%N,(t+4)%N
        row_feedback=select+1
        q.append(basis(rows,row_feedback))
        projected=[F(0)]+[F(3,4)*d[(i-t)%N] for i in range(N)]+[F(1,4),F(0)]
        cy=[dot(projected,col) for col in zip(*C)]
        assert cy[t]-max(v for j,v in enumerate(cy) if j!=t)>F(9,100)
        b=[cy[t]-z for z in cy]
        a=[u-dot(projected,col) for u,col in zip(R[row_feedback],zip(*R))]
        H0=a[t]-a[alt]+b[alt]
        lam=(a[t]-a[alt])/H0
        w=(b[alt]-a[alt])/H0
        assert (H0,lam,w)==(F(541,425),F(5743,8656),F(5503,10820))
        z=[(1-lam)*u+lam*v for u,v in zip(a,b)]
        assert TARGET<lam-6*TOL<lam+6*TOL<1-TARGET
        assert 0<w-6*TOL<w+6*TOL<1
        assert z[t]==z[alt]==F(15488421,73576000)>TARGET+14*TOL
        assert all(z[j]-z[t]>28*TOL for j in range(cols) if j not in (t,alt))
        # Both primal regrets equal z[t]. The strictly best physical row is forced.
        y=mix(basis(cols,t),basis(cols,alt),w)
        ys.append(y)
        gain=[dot(row,y) for row in R]
        assert gain[row_feedback]-max(v for i,v in enumerate(gain) if i!=row_feedback)>12*TOL
        assert regrets(R,C,projected,y)==(z[t],z[t])
        col_gain=C[row_feedback][t]-dot(C[row_feedback],y)
        assert col_gain==F(228631,1082000)>TARGET+6*TOL
        # The reference LP has exactly one primal choice, even allowing all columns.
        rr=(t+3)%N+1
        eta=F(3,4)
        ref=[(1-eta)*(au-av)+eta*(max(C[row_feedback])-cv)
             for au,av,cv in zip(R[rr],R[row_feedback],C[row_feedback])]
        assert ref[select]==ref[Fcol]==min(ref)==F(21,100)
        assert all(v>min(ref) for j,v in enumerate(ref) if j not in (select,Fcol))
        assert min(ref)>max(TARGET,TARGET*F(4,5)/(1-TARGET))
        ref_y=mix(basis(cols,select),basis(cols,Fcol),F(1,2))
        ys_ref.append(ref_y)
        assert regrets(R,C,q[-1],ref_y)==(min(ref),min(ref))
        assert R[rr][select]-R[row_feedback][select] != R[rr][Fcol]-R[row_feedback][Fcol]
    min_adv=min(dot(x,[row[Fcol]-dot(row,y) for row in C]) for x in q for y in ys)
    assert min_adv==F(11437,54100)>TARGET+6*TOL
    # Both fractional witnesses are from the first two actual reference LP outputs.
    for i in range(N):
        j=(i+1)%N
        # After two primaries and one reference (five LPs including initialization)
        # one fixed convex combination of full-game deviations rules out this pool.
        row_dev=1+(i+3)%N
        col_dev=(i+2)%N
        def combined(x,y):
            ay=[dot(row,y) for row in R]
            bc=[dot(x,col) for col in zip(*C)]
            return ((ay[row_dev]-dot(x,ay))*15+(bc[col_dev]-dot(y,bc))*37)/52
        five_cost=min(combined(x,y) for x in (q[i],q[j]) for y in (ys[i],ys[j],ys_ref[i]))
        assert five_cost==F(21,100)>TARGET+12*TOL
        xx=mix(q[i],q[j],F(1,2))
        for factor, gains in ((F(45,71),(F(5547,28400),)*2),
                              (F(5,8),(F(631,3200),F(621,3200)))):
            yy=mix(ys_ref[i],ys_ref[j],factor)
            assert regrets(R,C,xx,yy)==gains and max(gains)<TARGET
    # x=uniform ordinary, y=the previously unused single column F.
    full_row=[F(0)]+[F(1,N)]*N+[F(0),F(0)]
    assert regrets(R,C,full_row,basis(cols,Fcol))==(0,0)
    # Rounding bounds: coordinate payoffs move by <=tol and differences by <=2tol.
    # The denominator H moves by <=4tol. Thus w and lambda move by <=6tol.
    assert (3+4*w)/(H0-4*TOL)<6 and (2+4*lam)/(H0-4*TOL)<6
    assert F(3,4)*2*rows/F(10**7)<TOL
    print('11x10; 8 forced phases; exact primary value =',z[t])
    print('All 64 full-history primary corners: min guard gain =',min_adv)
    print('Secondary value =',min(ref),'; mixed secondary regrets =',F(5547,28400))
    print('With only the first reference column the full mixed pool has maximum-regret lower bound',five_cost)
    print('All strict claims tolerate a projected center l1 error of',TOL)
    print('Uniform ordinary rows and the guard column: exact equilibrium.')
    print('Cheapest checks: minimum pure maximum regret:',pure_min,
          '; uniform pair:',str(uniform_pair[0]),str(uniform_pair[1]))
    print('All pairs of security minimizers have regrets 21/100, 0.')

def serialized_game():
    R,C,_=game()
    return {name:[[str(v) for v in row] for row in A] for name,A in (('R',R),('C',C))}

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-game',type=Path)
    args=parser.parse_args()
    check()
    if args.write_game:
        args.write_game.write_text(json.dumps(serialized_game(),indent=2)+'\n',encoding='utf8')
