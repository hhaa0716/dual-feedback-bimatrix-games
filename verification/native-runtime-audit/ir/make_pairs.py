"""Locate a specific pair of build artifacts by module path and published SHA-256."""
import argparse
import hashlib
import json
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find(roots,rel,expected):
    if not expected:
        return "-"
    for root in roots:
        f=root/rel
        if f.is_file() and digest(f)==expected:
            return str(f.resolve())
    raise ValueError(f"matching object unavailable: {rel}, sha256 {expected}")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--manifest",type=Path,required=True)
    p.add_argument("--old-root",type=Path,action="append",required=True)
    p.add_argument("--new-root",type=Path,action="append",required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    rows=[]
    for item in json.loads(a.manifest.read_text())["modules"]:
        rel=Path(*item["module"].split(".")).with_suffix(".olean")
        old=find(a.old_root,rel,item["old_sha256"])
        new=find(a.new_root,rel,item["new_sha256"]) if item["category"]!="group" else old
        rows.append("\t".join([item["module"],old,new]))
    a.out.write_text("\n".join(rows)+"\n",encoding="utf8")
