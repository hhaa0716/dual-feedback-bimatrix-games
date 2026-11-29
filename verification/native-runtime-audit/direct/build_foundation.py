"""Build only the frozen project dependencies of the Boolean predicate evaluator."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


ROOTS = ("NativeForest.Shape", "Leaf35FastPass")
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle",type=Path,required=True)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--packages",type=Path,help="default: .lake/packages within --bundle")
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--list",action="store_true",help="print verified sources and exit")
    args=parser.parse_args()
    bundle=args.bundle.resolve()
    manifest=json.loads((bundle/"closure.json").read_text(encoding="utf8"))
    modules=manifest["modules"]
    rows={}
    def visit(module):
        if module in rows:
            return
        expected=modules[module]
        for dependency in expected["imports"]:
            if dependency in modules:
                visit(dependency)
        source=Path("src",*module.split(".")).with_suffix(".lean")
        source_sha=sha(bundle/source)
        if source_sha!=expected["sha256"]:
            raise ValueError(f"changed source for {module}")
        rows[module]={"source":source.as_posix(),"source_sha256":source_sha}
    for root in ROOTS:
        visit(root)
    if args.list:
        print("\n".join(rows))
        return
    if not args.out:
        parser.error("use --out or --list")
    lean=shutil.which(args.lean)
    if not lean:
        raise ValueError("missing Lean")
    lean=os.path.abspath(lean)
    version=subprocess.check_output([lean,"--version"],cwd=bundle,encoding="utf8").strip()
    if "4.33.1" not in version or PIN not in version:
        raise ValueError(version)
    packages=args.packages.resolve() if args.packages else bundle/".lake/packages"
    external=[]
    for pkg in json.loads((bundle/"lake-manifest.json").read_text(encoding="utf8"))["packages"]:
        source=packages/pkg["name"]
        head=subprocess.check_output(["git","-C",str(source),"rev-parse","HEAD"],encoding="utf8").strip()
        if head!=pkg["rev"]:
            raise ValueError(f"wrong package revision for {pkg['name']}")
        lib=source/".lake/build/lib/lean"
        if lib.is_dir():
            external.append(str(lib))
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    (out/"logs").mkdir()
    objects=out/"objects"
    objects.mkdir()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(objects),*external]))
    report={"complete":False,"lean":version,"source_roots":ROOTS,
            "closure_sha256":sha(bundle/"closure.json"),"modules":rows}
    for module,row in rows.items():
        source=bundle/row["source"]
        obj=(objects/Path(*module.split("."))).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        log=out/"logs"/(module+".log")
        with log.open("wb") as f:
            proc=subprocess.run([lean,"-j1","-DwarningAsError=true","-R",str(bundle/"src"),
                                 "-o",str(obj),str(source)],env=env,cwd=bundle,stdout=f,stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(f"Lean exited with code {proc.returncode} for {module}: {log}")
        row.update(object_sha256=sha(obj),log_sha256=sha(log),compile_exit=0)
        print(module,flush=True)
    report["complete"]=True
    (out/"receipts.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")


if __name__=="__main__":
    main()
