"""Compare the module images supplying external calls and constructor roots in both contexts."""
import argparse
import hashlib
import json
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    rows=[json.loads(line) for line in path.read_text(encoding="utf8").splitlines()]
    return {name:(owner,Path(image)) for name,owner,image in rows}


def images(p):
    return {suffix:digest(x) for suffix in [".olean",".olean.private",".ir"] if (x:=p.with_suffix(suffix)).is_file()}


def compare(args):
    old, new = read(args.old), read(args.new)
    expected=set(args.names.read_text(encoding="utf8").splitlines())
    if old.keys()!=expected or new.keys()!=expected:
        raise ValueError("incomplete owner output")
    modules={}; rows={}
    for s in sorted(expected):
        a,ap=old[s]; b,bp=new[s]
        if not a or a!=b:
            raise ValueError(f"cannot match the owner of {s}: {a}/{b}")
        if not (a.startswith("Init.") or a=="Init" or a=="Feedback.Cube.Cover"):
            raise ValueError(f"review unclassified external dependency {s} from {a}")
        if a not in modules:
            l,r=images(ap),images(bp)
            if not l or l!=r:
                raise ValueError("owner's executable/kernel images differ: "+a)
            modules[a]=l
        rows[s]=a
    args.out.write_text(json.dumps(dict(complete=True,owner_for=rows,file_hashes_by_module=modules),indent=2)+"\n",encoding="utf8")
    print("all",len(rows),"external/root names resolve to",len(modules),"matching module images")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ["old","new","names","out"]:p.add_argument(name,type=Path)
    compare(p.parse_args())
