"""Short-horizon experimental version of 03A, with an exact check of every output.

LPs use HiGHS dual simplex in binary64. The compressed schedules and the rational
reconstruction below are experimental choices, without a general termination bound.
"""
from fractions import Fraction as Q
from pathlib import Path
import os
import sys

import numpy as np
from scipy.optimize import linprog

BASE = Path(__file__).resolve().parents[1]
PAPER = Path(os.environ.get("SHORT03_PAPER", BASE))
sys.path.insert(0, str(PAPER / "experiments/ts-postprocessing/lp"))
from paper_lp import solve_kite

TARGET = Q(3967, 20000)
REF = Q(1, 5)
REF_CUTOFF = TARGET * (1 - REF) / (1 - TARGET)
LP_TOL = 2e-8


def rational(value):
    if isinstance(value, (np.integer, int)):
        return Q(int(value))
    if isinstance(value, (np.floating, float)):
        return Q(str(value))
    return Q(value)


def on_grid(v, den):
    """Largest-remainder simplex rounding, with first-index tie breaking."""
    if den is None:
        return v
    scaled = [a * den for a in v]
    units = [a.numerator // a.denominator for a in scaled]
    leftover = den - sum(units)
    assert 0 <= leftover < len(v)
    ranking = sorted(range(len(v)), key=lambda i: scaled[i] - units[i], reverse=True)
    for i in ranking[:leftover]:
        units[i] += 1
    return tuple(Q(a, den) for a in units)


def from_lp(v, den=10**12):
    if min(v) < -LP_TOL or abs(sum(v)-1)>LP_TOL:
        raise ArithmeticError("LP did not return a numerical simplex point")
    nums = [Q.from_float(max(float(a), 0.0)) for a in v]
    total = sum(nums)
    return on_grid(tuple(a / total for a in nums), den)


def pure(m, i):
    return tuple(Q(int(k == i)) for k in range(m))


def security(A):
    """A single LP gives row maximin and column minimax strategies."""
    m, n = A.shape
    res = linprog(np.r_[np.zeros(m), -1.0],
        A_ub=np.column_stack([-A.T, np.ones(n)]), b_ub=np.zeros(n),
        A_eq=[np.r_[np.ones(m), 0.0]], b_eq=[1.0], bounds=[(0,None)]*m+[(None,None)],
        method="highs-ds", options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    if not res.success:
        raise ArithmeticError(res.message)
    row = from_lp(res.x[:-1])
    col = from_lp(-res.ineqlin.marginals)
    if (abs(min(np.asarray(row, dtype=float) @ A) + res.fun) > LP_TOL
            or abs(max(A @ np.asarray(col, dtype=float)) + res.fun) > LP_TOL):
        raise ArithmeticError("Security primal/dual residual exceeds tolerance")
    return -res.fun, row, col


def losses(R, C, x, y):
    """Pure deviations suffice for every real mixed deviation by linearity."""
    suppx=[(i,a) for i,a in enumerate(x) if a]
    suppy=[(j,b) for j,b in enumerate(y) if b]
    rp=[sum(row[j]*b for j,b in suppy) for row in R]
    cp=[sum(a*C[i][j] for i,a in suppx) for j in range(len(y))]
    i=max(range(len(rp)),key=rp.__getitem__)
    j=max(range(len(cp)),key=cp.__getitem__)
    return rp[i]-sum(a*rp[k] for k,a in suppx), cp[j]-sum(b*cp[k] for k,b in suppy), i, j


def exact_candidate(R, C, x, y, p, cutoff):
    a, b, i, j = losses(R,C,x,y)
    if (1-p)*max(a,b) + p*min(a,b) > cutoff:
        return None
    if a>TARGET:
        keep = TARGET/a
        x=tuple(keep*v + (1-keep)*int(k==i) for k,v in enumerate(x))
    elif b>TARGET:
        keep = TARGET/b
        y=tuple(keep*v + (1-keep)*int(k==j) for k,v in enumerate(y))
    return x,y


def solve(R, C, K=1, T=16, h=Q(1,2), ratio=64, grid=10**12, trace=False):
    h, ratio = rational(h),rational(ratio)
    if not (K >= 1 and T>=1 and 0<h<=1 and ratio>=1 and
            (grid is None or isinstance(grid,int) and grid>0)):
        raise ValueError("Invalid short schedule")
    original_R=tuple(tuple(map(rational,row)) for row in R)
    original_C=tuple(tuple(map(rational,row)) for row in C)
    R,C=original_R,original_C
    if not R or not R[0] or len(R)!=len(C) or any(len(r)!=len(R[0]) for r in (*R,*C)):
        raise ValueError("Expected two nonempty equal-size rectangular matrices")
    if any(a<0 or a>1 for table in (R,C) for row in table for a in row):
        raise ValueError("Payoffs must lie in [0,1]")
    A,B=np.asarray(R,dtype=float),np.asarray(C,dtype=float)
    rv,rs,rc=security(A)
    cv,cs,cc=security(B.T)
    states=[]; calls=2; rejected=0
    swap=False

    def result(stage,t,pair=None):
        d=dict(stage=stage,rounds=t,lp_calls=calls,swapped=bool(swap),numeric_gate_rejections=rejected,certificate=None)
        if trace: d["trace"]=states
        if pair is None: return d
        x,y=pair[::-1] if swap else pair
        a,b,_,_=losses(original_R,original_C,x,y)
        assert sum(x)==sum(y)==1 and min(x)>=0 and min(y)>=0
        if max(a,b)>TARGET:
            raise ArithmeticError("Output failed the original, exact regret test")
        d["certificate"]=dict(x=list(map(str,x)),y=list(map(str,y)),row_regret=str(a),column_regret=str(b))
        return d

    if max(rv,cv)<=float(TARGET)+LP_TOL:
        a,b,*_=losses(R,C,cc,rc)
        if max(a,b)<=TARGET: return result("security",0,(cc,rc))
        rejected+=1
    if cv>rv+1e-12:
        R,C=tuple(zip(*C)),tuple(zip(*R))
        A,B=B.T,A.T
        rs=cs; swap=True
    branches=[pure(len(R),0) for _ in range(K)]
    steps=[h/(ratio**i) for i in range(K)]
    for t in range(1,T+1):
        x=tuple(v/4 + sum(w)*3/(4*K) for v,w in zip(rs,zip(*branches)))
        p=solve_kite(A,B,np.asarray(x,dtype=float),float(TARGET)); calls+=1
        q=from_lp(p.q)
        diag=dict(primary=float(p.value), feedback=list(map(str,q))) if trace else None
        if trace: states.append(diag)
        if p.value<=float(TARGET)+LP_TOL:
            pair=exact_candidate(R,C,x,from_lp(p.y),TARGET,TARGET)
            if pair: return result("primary",t,pair)
            rejected+=1
        q_np = np.asarray(q,dtype=float)
        a=A.max(axis=0)-q_np@A
        z=q_np@B; b=z.max()-z
        score=(1-float(TARGET))*np.maximum(a,b)+float(TARGET)*np.minimum(a,b)
        if trace: diag["min_pure"]=float(score.min())
        for j in np.flatnonzero(score<=float(TARGET)+LP_TOL):
            pair=exact_candidate(R,C,q,pure(len(R[0]),int(j)),TARGET,TARGET)
            if pair: return result("pure",t,pair)
            rejected+=1
        s=solve_kite(A,B,q_np,float(REF)); calls+=1
        if trace: diag["secondary"]=float(s.value)
        if s.value<=float(REF_CUTOFF)+LP_TOL:
            pair=exact_candidate(R,C,q,from_lp(s.y),REF,REF_CUTOFF)
            if pair: return result("secondary",t,pair)
            rejected+=1
        if t<T:
            branches=[on_grid(tuple((1-step)*a+step*b for a,b in zip(br,q)),grid) for step,br in zip(steps,branches)]
    return result("cap",T)
