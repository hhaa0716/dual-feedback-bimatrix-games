"""Compare every native axiom's decoded concrete arguments with the release's direct replay."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def matches(a):
    rows={}
    for line in a.goals.read_text(encoding="utf8").splitlines():
        ax,(mode,branch,endpoints,word)=json.loads(line)
        m=re.fullmatch(r"Feedback\.Cube\.New35\.Forest\.(p\d{3}_\d{4})\._native\.native_decide\.ax_\d+(?:_\d+)*",ax)
        if not m or m[1] in rows:
            raise ValueError("name not expected or repeated: "+ax)
        if mode not in ["Feedback.Cube.New35.fastPass","Feedback.Cube.New35.pass"] or not re.fullmatch(r"Feedback\.CubeCover\.Branch\.b[0-4]",branch):
            raise ValueError("unknown predicate/branch for "+ax)
        rows[m[1]]=(ax,["fast" if mode.endswith(".fastPass") else "pass",branch.rsplit(".",1)[1],*map(str,endpoints),word])
    checked={}
    for chunk in sorted(a.chunks.glob("chunk-*.tsv")):
        for line in chunk.read_text(encoding="ascii").splitlines():
            name,*data=line.split("\t")
            if name in checked or name not in rows or data!=rows[name][1]:
                raise ValueError(f"piece mismatch: {name}")
            checked[name]={"native_axiom":rows[name][0],"mode":data[0],"branch":data[1],"box":[int(x) for x in data[2:-1]],
                           "tree_sha256":hashlib.sha256(data[-1].encode("ascii")).hexdigest(),"leaves":data[-1].count("L")}
    if checked.keys()!=rows.keys() or len(rows)!=902 or sum(x["leaves"] for x in checked.values())!=619425:
        raise ValueError("incomplete concrete goal reconciliation")
    fast=sum(r["mode"]=="fast" for r in checked.values())
    if fast!=894:
        raise ValueError("unexpected number of accelerated checks")
    report=dict(complete=True,matched_pieces=len(checked),fast_pieces=fast,pass_pieces=len(checked)-fast,
                leaves=sum(x["leaves"] for x in checked.values()),by_piece=dict(sorted(checked.items())))
    a.out.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print("exact native axiom goal / direct input matches:",len(checked),"pieces,",report["leaves"],"leaves")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ["goals","chunks","out"]:p.add_argument(name,type=Path)
    matches(p.parse_args())
