"""Compare the serializations of every canonical and accelerated instruction table."""
import argparse
import hashlib
import json
from pathlib import Path


def digest(b):
    return hashlib.sha256(b).hexdigest()


def load(path):
    data=path.read_bytes()
    rows=data.decode("utf8").splitlines()
    result={}; i=0
    while i<len(rows):
        tag,slot,mode,register,number=rows[i].split("\t")
        if tag!="slot" or mode not in ("canonical","accelerated"):raise ValueError(rows[i])
        count=int(number);instr=rows[i+1:i+1+count]
        if len(instr)!=count or any(not row.startswith(("v ","c ","b ","u ")) for row in instr):raise ValueError(slot)
        key=slot+"/"+mode
        if key in result:raise ValueError("duplicate slot: "+key)
        result[key]=dict(instructions=count,result_register=int(register),sha256=digest(("\n".join(instr)+"\n").encode("utf8")))
        i+=count+1
    return data,result


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for a in ["original","frozen","output"]:p.add_argument(a,type=Path)
    args=p.parse_args()
    a,ma=load(args.original);b,mb=load(args.frozen)
    if a!=b or ma!=mb or len(ma)!=80:raise ValueError("complete 40-program table differs")
    report=dict(complete=True,programs=40,representations=2,overall_sha256=digest(a),slots=dict(sorted(ma.items())))
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print("All 40 canonical and 40 accelerated instruction tables and result registers match; sha256",report["overall_sha256"])
