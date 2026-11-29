"""Extract the exact evaluations enforced by frozen Piece declarations."""
import argparse
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
PATTERN = re.compile(
    r'^def (p\d{3}_\d{4}) : Piece \.(b[0-4]) '
    r'⟨⟨(-?\d+), (-?\d+)⟩, ⟨(-?\d+), (-?\d+)⟩, ⟨(-?\d+), (-?\d+)⟩⟩ where\n'
    r'  tree := Feedback\.Cube\.NativeForest\.shape "([Lzuv]+)"\n'
    r'  ok := by (rw \[← fastPass_eq\]; )?native_decide$', re.M)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def prepare(bundle, destination, count, sample):
    destination.mkdir(parents=True, exist_ok=False)
    manifest = json.loads((bundle / "closure.json").read_text(encoding="utf-8"))
    rows = []
    seen = set()
    for module, info in sorted(manifest["modules"].items()):
        if not re.fullmatch(r"Feedback35\.Cube\.Forest\.Group\d+_\d+", module):
            continue
        file = (bundle/"src"/Path(*module.split("."))).with_suffix(".lean")
        if sha(file.read_bytes()) != info["sha256"]:
            raise ValueError(f"source hash mismatch in {module}")
        body = file.read_text(encoding="utf-8")
        matches = PATTERN.findall(body)
        if len(matches)!=info["native_decide_sites"] or len(matches)!=len(re.findall(r"^def ",body,re.M)):
            raise ValueError(f"unrecognized Piece source in {module}")
        for name,br,z0,z1,u0,u1,v0,v1,word,is_fast in matches:
            if name in seen:
                raise ValueError(f"duplicate Piece: {name}")
            seen.add(name)
            depth = 0
            for token in word:
                depth += 1 if token=="L" else -1
                if depth<1:
                    raise ValueError(f"invalid postorder shape in {name}")
            if depth!=1:
                raise ValueError(f"invalid root in {name}")
            row = [name, "fast" if is_fast else "pass", br,z0,z1,u0,u1,v0,v1,word]
            rows.append((module, word.count("L"), row))
    if (len(rows),sum(r[1] for r in rows),sum(r[2][1]=="fast" for r in rows))!=(902,619425,894):
        raise ValueError("unexpected published inventory")
    chunk_rows=[[] for _ in range(count)]
    leaf_counts=[0]*count
    for m,leaves,row in sorted(rows,key=lambda r:(-r[1],r[2][0])):
        if sample is not None and not m.endswith("."+sample):
            continue
        i=leaf_counts.index(min(leaf_counts))
        chunk_rows[i].append(row);leaf_counts[i]+=leaves
    summary = {"frozen_closure_sha256":sha((bundle/"closure.json").read_bytes()),"chunks":[]}
    for i,group in enumerate(chunk_rows):
        if not group:
            raise ValueError("empty chunk; invalid group or too many chunks")
        file = destination/f"chunk-{i:02d}.tsv"
        file.write_bytes("".join("\t".join(row)+"\n" for row in group).encode("ascii"))
        summary["chunks"].append({"file":file.name,"sha256":sha(file.read_bytes()),
                                  "pieces":len(group),"leaves":leaf_counts[i]})
    (destination/"inventory.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
    print(sum(e["pieces"] for e in summary["chunks"]),sum(leaf_counts))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--chunks",type=int,default=1)
    parser.add_argument("--group")
    args=parser.parse_args()
    if args.chunks<1:
        parser.error("positive chunk count required")
    prepare(args.bundle,args.out,args.chunks,args.group)
