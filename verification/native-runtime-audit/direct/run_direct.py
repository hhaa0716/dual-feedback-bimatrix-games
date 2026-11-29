"""Re-evaluate the frozen boolean goals using one Lean process per chunk."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time

from direct import prepare

HERE = Path(__file__).resolve().parent
PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", type=Path, required=True)
    p.add_argument("--foundation",type=Path,required=True,help="directory with objects/ and receipts.json")
    p.add_argument("--packages",type=Path,required=True,help="existing Lake packages directory")
    p.add_argument("--native-receipt",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--lean",default="lean")
    p.add_argument("--workers",type=int,choices=range(1,5),default=2)
    p.add_argument("--chunks",type=int,help="number of independent, bounded-duration Lean runs; default 48, or 1 for a group")
    p.add_argument("--group",help="one frozen group for a small pilot")
    a=p.parse_args(); bundle=a.bundle.resolve(); foundation=a.foundation.resolve()
    chunk_count=a.chunks if a.chunks is not None else (1 if a.group else 48)
    if not 1<=chunk_count<=902:
        p.error("--chunks must be between 1 and 902")
    selected=shutil.which(a.lean)
    if selected is None:
        raise ValueError(f"missing Lean: {a.lean}")
    lean=os.path.abspath(selected)
    ver=subprocess.check_output([lean,"--version"],cwd=bundle,encoding="utf8").strip()
    if PIN not in ver or "4.33.1" not in ver:
        raise ValueError(f"unexpected Lean: {ver}")
    manifest=json.loads((bundle/"closure.json").read_text())
    receipt_bytes=(foundation/"receipts.json").read_bytes()
    rec=json.loads(receipt_bytes)
    if rec["closure_sha256"]!=digest(bundle/"closure.json"):
        raise ValueError("foundation closure differs from frozen bundle")
    mods=manifest["modules"]; verified={}
    def visit(m):
        if m in verified: return
        for dep in mods[m]["imports"]:
            if dep in mods: visit(dep)
        path=Path(*m.split("."))
        meta=rec["modules"][m]
        obj=foundation/"objects"/path.with_suffix(".olean")
        if digest(obj)!=meta["object_sha256"] or digest(bundle/"src"/path.with_suffix(".lean"))!=meta["source_sha256"] or meta["source_sha256"]!=mods[m]["sha256"]:
            raise ValueError(f"source/object mismatch for {m}")
        verified[m]=meta["object_sha256"]
    visit("NativeForest.Shape");visit("Leaf35FastPass")
    plugin_rec=a.native_receipt.resolve(); cfg=json.loads(plugin_rec.read_text())
    suffix={"win32":".dll","darwin":".dylib","linux":".so"}[sys.platform]
    fields={"complete":True,"source_sha256":mods["FastCubeMachine"]["sha256"],"platform":sys.platform,
            "closure_sha256":rec["closure_sha256"],
            "machine":platform.machine(),"library":"FastCubeMachine"+suffix,"lean_version":ver,
            "lean_commit":PIN,"builder_sha256":digest(bundle/"optional-native/build_plugin.py"),
            "smoke_sha256":digest(bundle/"optional-native/PluginSmoke.lean")}
    if any(cfg.get(key)!=wanted for key,wanted in fields.items()): raise ValueError("invalid native build receipt")
    if len(cfg.get("commands",[]))!=3 or any(c.get("exit")!=0 for c in cfg["commands"]):
        raise ValueError("incomplete native build and plugin smoke")
    if mods["FastCubeMachine"]["imports"] and any(m in mods for m in mods["FastCubeMachine"]["imports"]):
        raise ValueError("plugin now imports another project module; re-evaluate its source closure")
    dll=plugin_rec.parent/cfg["library"]
    if digest(dll)!=cfg["library_sha256"]: raise ValueError("native library changed")
    search=[str(foundation/"objects")]
    for pkg in json.loads((bundle/"lake-manifest.json").read_text())["packages"]:
        source=a.packages.resolve()/pkg["name"]
        rev=subprocess.check_output(["git","-C",str(source),"rev-parse","HEAD"],encoding="utf8").strip()
        if rev!=pkg["rev"]: raise ValueError(f"wrong dependency revision: {pkg['name']}")
        lib=source/".lake/build/lib/lean"
        if lib.is_dir(): search.append(str(lib))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(search))
    prefix=Path(subprocess.check_output([lean,"--print-prefix"],cwd=bundle,encoding="utf8").strip())
    key = "PATH" if sys.platform=="win32" else "DYLD_LIBRARY_PATH" if sys.platform=="darwin" else "LD_LIBRARY_PATH"
    extra=[prefix/"bin"] if sys.platform=="win32" else [prefix/"lib/lean",prefix/"lib"]
    env[key]=os.pathsep.join([*map(str,extra),*([env[key]] if env.get(key) else [])])
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    (out/"foundation-receipts.snapshot").write_bytes(receipt_bytes)
    prepare(bundle,out/"input",chunk_count,a.group)
    inventory=json.loads((out/"input/inventory.json").read_text())
    def run_chunk(entry):
        path=out/"input"/entry["file"]
        if digest(path)!=entry["sha256"]: raise ValueError(path)
        expect=[line.split("\t")[:2] for line in path.read_text().splitlines()]
        started=time.monotonic()
        args=[lean,"-j1","-DwarningAsError=true","--plugin="+str(dll),"-R",str(HERE),
              "--run",str(HERE/"CheckPieces.lean"),str(path)]
        log=out/(path.stem+".txt")
        with log.open("wb") as f:
            proc=subprocess.run(args,cwd=bundle,env=env,stdout=f,stderr=subprocess.STDOUT)
        values=[s.split("\t") for s in log.read_text(encoding="utf8").splitlines()]
        if proc.returncode or [s[:2] for s in values]!=expect or not all(
                len(s)==4 and s[2]=="true" and re.fullmatch(r"\d+",s[3]) for s in values):
            raise ValueError(f"failed or incomplete output for {path.name}: {log}")
        return dict(**entry,exit=proc.returncode,elapsed_s=time.monotonic()-started,
                    predicate_time_ms=sum(int(s[3]) for s in values),log_sha256=digest(log))
    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        checked=list(pool.map(run_chunk,inventory["chunks"]))
    for module,expected in verified.items():
        obj=foundation/"objects"/Path(*module.split(".")).with_suffix(".olean")
        if digest(obj)!=expected:
            raise ValueError(f"an imported object changed during evaluation: {module}")
    if digest(dll)!=cfg["library_sha256"]:
        raise ValueError("native library changed during evaluation")
    report=dict(complete=True,chunks=checked,workers=a.workers,total_pieces=sum(x["pieces"] for x in checked),
                total_leaves=sum(x["leaves"] for x in checked),closure_sha256=rec["closure_sha256"],
                input_receipts_sha256=hashlib.sha256(receipt_bytes).hexdigest(),object_sha256=verified,
                plugin_sha256=cfg["library_sha256"],native_receipt_sha256=digest(plugin_rec),
                native_build_closure_sha256=cfg["closure_sha256"],plugin_source_sha256=cfg["source_sha256"],
                evaluator_sha256=digest(HERE/"CheckPieces.lean"),lean=ver,
                scope="direct boolean evaluation, using frozen source geometry; no forest proof objects imported")
    (out/"result.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print(f"Direct evaluation passed for {report['total_pieces']} pieces and {report['total_leaves']} leaves.")


if __name__=="__main__":
    main()
