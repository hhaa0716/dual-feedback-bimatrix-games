"""Compare the fixed-y line certificate with the native short solver and inexpensive controls."""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "obstruction"))
import panels
import solver as lp
import slow_anchor
from segment import interval_on_segment

S = lp.TARGET
GRID = 10**12


def normal_form(X):
    return tuple(tuple(map(lp.rational, row)) for row in X)


def cert(R,C,x,y):
    assert sum(x)==sum(y)==1 and min(x)>=0 and min(y)>=0
    a,b,*_ = lp.losses(R,C,x,y)
    if max(a,b)>S:
        return None
    return {"x":list(map(str,x)), "y":list(map(str,y)), "regret":[str(a),str(b)]}


def probes(R,C,rv,rs,rc,cv,cs,cc):
    """Standalone controls. The minimax-pair control uses the same first two security LPs."""
    profile = cert(R,C,cc,rc)
    a=np.asarray(R,dtype=float); b=np.asarray(C,dtype=float)
    m,n=a.shape
    row=a[0]; col=b[0]
    inequalities = np.vstack((a-row,col.max()-col))
    res=linprog(np.r_[np.zeros(n),1.0],A_ub=np.c_[inequalities,-np.ones(m+1)],b_ub=np.zeros(m+1),
                A_eq=[np.r_[np.ones(n),0.0]],b_eq=[1.0],bounds=[(0,None)]*n+[(None,None)],method="highs-ds")
    assert res.success
    return {"security_minimizers":profile,"fixed_first_row_lp":cert(R,C,lp.pure(m,0),lp.from_lp(res.x[:-1]))}


def gated(R,C,K,h,max_rounds,security,lp_cap=None):
    originalR,originalC=R,C
    rv,rs,rc,cv,cs,cc=security
    swap=False
    A,B=np.asarray(R,dtype=float),np.asarray(C,dtype=float)
    def accept(stage,t,calls,x,y,band=None):
        if swap: x,y=y,x
        payload=cert(originalR,originalC,x,y)
        assert payload is not None,stage
        return dict(stage=stage,round=t,lp_calls=calls,certificate=payload,interval=band)
    if max(rv,cv)<=float(S)+lp.LP_TOL and cert(R,C,cc,rc):
        return accept("security",0,2,cc,rc)
    if cv>rv+1e-12:
        R,C=tuple(zip(*C)),tuple(zip(*R))
        A,B=B.T,A.T
        rs=cs;swap=True
    m,n=A.shape
    states=[lp.pure(m,0)]*K
    steps=[h/64**i for i in range(K)]
    calls=2
    for t in range(1,max_rounds+1):
        if lp_cap is not None and calls >= lp_cap:
            return dict(stage="cap",round=t-1,lp_calls=calls,certificate=None,interval=None)
        x=tuple(a/4+3*sum(z)/(4*K) for a,z in zip(rs,zip(*states)))
        p=lp.solve_kite(A,B,np.asarray(x,dtype=float),float(S));calls+=1
        y,q=lp.from_lp(p.y),lp.from_lp(p.q)
        if p.value<=float(S)+lp.LP_TOL:
            pair=lp.exact_candidate(R,C,x,y,S,S)
            if pair:return accept("primary",t,calls,*pair)
        interval=interval_on_segment(R,C,x,q,y,S)
        if interval is not None:
            lo,hi=interval
            z=tuple((1-lo)*a+lo*b for a,b in zip(x,q))
            return accept("line",t,calls,z,y,[str(lo),str(hi)])
        q_arr=np.asarray(q,dtype=float)
        a=A.max(axis=0)-q_arr@A; z=q_arr@B;b=z.max()-z
        score=(1-float(S))*np.maximum(a,b)+float(S)*np.minimum(a,b)
        for j in np.flatnonzero(score<=float(S)+lp.LP_TOL):
            pair=lp.exact_candidate(R,C,q,lp.pure(n,int(j)),S,S)
            if pair:return accept("pure",t,calls,*pair)
        if lp_cap is not None and calls >= lp_cap:
            return dict(stage="cap",round=t,lp_calls=calls,certificate=None,interval=None)
        sec=lp.solve_kite(A,B,q_arr,float(lp.REF));calls+=1
        if sec.value<=float(lp.REF_CUTOFF)+lp.LP_TOL:
            pair=lp.exact_candidate(R,C,q,lp.from_lp(sec.y),lp.REF,lp.REF_CUTOFF)
            if pair:return accept("secondary",t,calls,*pair)
        if t<max_rounds:
            states=[lp.on_grid(tuple((1-step)*a+step*b for a,b in zip(z,q)),GRID)
                    for z,step in zip(states,steps)]
    return dict(stage="cap",round=max_rounds,lp_calls=calls,certificate=None,interval=None)


def structured():
    yield "slow_3x3","constructed",slow_anchor.R,slow_anchor.C
    half=json.loads((ROOT/"halfcycle/game.json").read_text(encoding="utf8"))
    yield "halfcycle_7x6","constructed",half["R"],half["C"]
    rg=np.random.default_rng(400319835)
    # Held-out, independently seeded family around each constructed game; entries on 1/10000 grid.
    for base,rows,cols in [("slow",slow_anchor.R,slow_anchor.C),("half",half["R"],half["C"])]:
        orig=np.asarray([normal_form(rows),normal_form(cols)],dtype=float)
        tables=np.rint(orig*10000).astype(int)
        for amp in [1,10,100,500]:
            for i in range(8):
                r,c=np.clip(tables+rg.integers(-amp,amp+1,size=tables.shape),0,10000)
                yield f"{base}_{amp}_{i}","heldout",panels._grid_table(r,10000),panels._grid_table(c,10000)


def summarize(results):
    report={}
    for group in ["panel","constructed","heldout"]:
        subset=[a for a in results if a["set"]==group]
        report[group]={"n":len(subset)}
        for key in ["security_minimizers","fixed_first_row_lp"]:
            report[group][key]=sum(bool(a[key]) for a in subset)
        for key in ["k1half","k1full","k4half"]:
            runs=[a[key] for a in subset]
            report[group][key]={
                "stages":dict(Counter(a["stage"] for a in runs)),
                "lp_calls":dict(Counter(a["lp_calls"] for a in runs)),
                "rounds":dict(Counter(a["round"] for a in runs)),
                "misses":[a["name"] for a in subset if a[key]["stage"]=="cap"]}
    return report


def main():
    records=[]
    inputs=[(n,"panel",r,c) for n,g,r,c in panels.cases()]+list(structured())
    for i,(name,group,rawR,rawC) in enumerate(inputs):
        R,C=normal_form(rawR),normal_form(rawC)
        A,B=np.asarray(R,dtype=float),np.asarray(C,dtype=float)
        sec=(*lp.security(A),*lp.security(B.T))
        row={"name":name,"set":group,**probes(R,C,*sec)}
        first=gated(R,C,1,Q(1,2),1,sec)
        for k,h,key in [(1,Q(1,2),"k1half"),(1,Q(1),"k1full"),(4,Q(1,2),"k4half")]:
            row[key]=first if first["stage"]!="cap" else gated(R,C,k,h,16,sec)
        records.append(row)
    out=Path(__file__).resolve().parent
    (out/"certificates.json").write_text(json.dumps(records,separators=(",",":"))+"\n",encoding="utf8")
    summary=summarize(records)
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf8")
    print(json.dumps(summary,indent=1))


if __name__=="__main__":
    main()
