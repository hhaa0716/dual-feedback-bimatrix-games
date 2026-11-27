"""Emit small independently checkable subtrees and a certified five-root assembly."""
from pathlib import Path
import argparse
from emit_lean import parse


def endpoints(box):
    return "⟨"+",".join(f"⟨{l},{h}⟩" for l,h in box)+"⟩"


def emit(trace,out,per_tree,per_module,first_module=0):
    with trace.open(encoding="ascii") as src:
        trees=[parse(src) for _ in range(5)][::-1]
        if next(src,None) is not None:
            raise ValueError("Unexpected trailing data")
    out.mkdir(parents=True,exist_ok=True)
    pieces=[]
    roots=[]
    def checked_term(code,name,branch,box,t,subs):
        if not t.axis:
            label=f"{name}_leaf{len(subs):02d}"
            subs.append(label)
            code += [f"private def {label} : Piece .b{branch} {endpoints(box)} where",
                     f"  tree := (.leaf ({t.upper} : ℤ))", "  correct := by decide +kernel",""]
            return label
        j="zuv".index(t.axis)
        lo,hi=box[j]
        mid=lo+(hi-lo)//2
        left,right=box.copy(),box.copy()
        left[j],right[j]=(lo,mid),(mid,hi)
        l=checked_term(code,name,branch,left,t.left,subs)
        r=checked_term(code,name,branch,right,t.right,subs)
        return f"(.merge .{t.axis} {l} {r})"
    def descend(t,branch,box):
        if t.size<=per_tree:
            name=f"subtree{len(pieces):05d}"
            pieces.append((name,branch,box,t))
            return name
        j="zuv".index(t.axis)
        lo,hi=box[j]
        mid=lo+(hi-lo)//2
        l,r=box.copy(),box.copy()
        l[j],r[j]=(lo,mid),(mid,hi)
        return f"(.merge .{t.axis} {descend(t.left,branch,l)} {descend(t.right,branch,r)})"
    scale=2**40
    z=[scale//4,3*scale//4,7*scale//8,scale,15*scale//8,4*scale]
    for i,t in enumerate(trees):
        box=[(z[i],z[i+1]),(scale//4,4*scale),(scale//4,4*scale)]
        roots.append(descend(t,i,box))
    ns="namespace Feedback.CubeCover.Computed\n"
    end="\nend Feedback.CubeCover.Computed\n"
    names=[]
    for k in range(0,len(pieces),per_module):
        mod=f"CheckedPart{k//per_module:04d}"
        names.append(mod)
        if k//per_module < first_module:
            continue
        code=["import Feedback.Cube.ForestInterface",ns,"set_option maxHeartbeats 0",
              "set_option maxRecDepth 50000","set_option Elab.async false",""]
        for name,branch,box,tree in pieces[k:k+per_module]:
            expr=checked_term(code,name,branch,box,tree,[])
            code += [f"def {name} : Piece .b{branch} {endpoints(box)} :=", f"  {expr}",""]
        (out/(mod+".lean")).write_text("\n".join(code)+end,encoding="utf-8",newline="\n")
    code=[*(f"import Feedback.Cube.Forest.{n}" for n in names),ns,
          "set_option maxHeartbeats 0","set_option maxRecDepth 18000",
          "def checkedRoots : (br : Branch) → Piece br (roots br)"]
    code += [f"  | .b{i} => {r}" for i,r in enumerate(roots)]
    code += ["","theorem objective_bound (p : Point) (hp : InsideCube p) :",
             "    Cube.finalObjective p.z p.u p.v ≤ -(1 / 1000000) :=",
             "  all_checked checkedRoots p hp",end]
    (out/"Finish.lean").write_text("\n".join(code),encoding="utf-8",newline="\n")
    print(len(trees),"root trees,",len(pieces),"small independently reducible subtrees,",
          len(names),"separate compilation units")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace",type=Path)
    cli.add_argument("dest",type=Path)
    cli.add_argument("--per-tree",type=int,default=12)
    cli.add_argument("--per-module",type=int,default=16)
    cli.add_argument("--first-module",type=int,default=0)
    args=cli.parse_args()
    emit(args.trace,args.dest,args.per_tree,args.per_module,args.first_module)
