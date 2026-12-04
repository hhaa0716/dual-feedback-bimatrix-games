"""Independently re-read the saved strategies and check all entries in rational arithmetic."""
from fractions import Fraction
from pathlib import Path
import json
from panels import cases


def main():
    folder=Path(__file__).resolve().parent/"results"
    data=json.loads((folder/"bench-certs.json").read_text(encoding="utf8"))
    games={name:(r,c) for name,_,r,c in cases()}
    assert games.keys()==data["first"].keys()
    stat={"outputs":0,"caps":0}
    def check(name,run,limit):
        k=run["stage"]; t=run["rounds"]
        assert run["lp_calls"]==(2 if k=="security" else 2*t+2-int(k in ("primary","pure")))
        if k=="cap":
            assert t==limit and run["certificate"] is None
            stat["caps"]+=1
            return
        assert 0<=t<=limit
        cert=run["certificate"]; R,C=games[name]
        x=list(map(Fraction,cert["x"])); y=list(map(Fraction,cert["y"]))
        assert len(x)==len(R) and len(y)==len(R[0]) and sum(x)==sum(y)==1 and min(x+y)>=0
        rp=[sum(row[j]*p for j,p in enumerate(y) if p) for row in R]
        cp=[sum(row[j]*p for row,p in zip(C,x) if p) for j in range(len(y))]
        rg, cg=max(rp)-sum(a*b for a,b in zip(x,rp)),max(cp)-sum(a*b for a,b in zip(y,cp))
        assert (rg,cg)==(Fraction(cert["row_regret"]),Fraction(cert["column_regret"]))
        assert max(rg,cg)<=Fraction(3967,20000)
        stat["outputs"]+=1
    for name,run in data["first"].items():
        check(name,run,1)
    assert {name for name,run in data["first"].items() if run["stage"]=="cap"}==data["extended"].keys()
    for name,runs in data["extended"].items():
        for run in runs.values():
            check(name,run,data["tmax"])
    print("Verified",stat,"from",len(games),"rational games.")


if __name__=="__main__":
    main()
