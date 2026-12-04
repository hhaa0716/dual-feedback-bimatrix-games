"""Replay published line-benchmark strategy certificates using direct pure-deviation sums."""
import json
from fractions import Fraction as F
from pathlib import Path

import run

def main():
    here=Path(__file__).resolve().parent
    records=json.loads((here/"certificates.json").read_text(encoding="utf8"))
    games=[(name,R,C) for name,group,R,C in run.panels.cases()]+[(n,r,c) for n,g,r,c in run.structured()]
    assert len(records)==len(games)
    checked=0
    for rec,(name,R,C) in zip(records,games):
        assert rec["name"]==name
        R,C=run.normal_form(R),run.normal_form(C)
        m,n=len(R),len(R[0])
        unique={json.dumps(v,sort_keys=True):v for v in
                [rec["security_minimizers"],rec["fixed_first_row_lp"],*[rec[k]["certificate"] for k in ("k1half","k1full","k4half")]] if v}
        for saved in unique.values():
            x,y=tuple(map(F,saved["x"])),tuple(map(F,saved["y"]))
            assert len(x)==m and len(y)==n and min(*x,*y)>=0 and sum(x)==sum(y)==1
            rvals=[sum(yj*rij for yj,rij in zip(y,row) if yj) for row in R]
            cvals=[sum(xi*cij for xi,cij in zip(x,col) if xi) for col in zip(*C)]
            a=max(rvals)-sum(xi*ri for xi,ri in zip(x,rvals) if xi)
            b=max(cvals)-sum(yj*cj for yj,cj in zip(y,cvals) if yj)
            assert [a,b]==list(map(F,saved["regret"])) and max(a,b)<=F(3967,20000)
            checked+=1
    summary=run.summarize(records)
    # Round/LP histograms are integer-keyed before JSON encoding.
    assert json.loads(json.dumps(summary))==json.loads((here/"summary.json").read_text(encoding="utf8"))
    print(f"Passed {checked} distinct strategy records across {len(records)} inputs.")

if __name__=="__main__":
    main()
