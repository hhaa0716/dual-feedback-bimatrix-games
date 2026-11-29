"""Classify the reachable Lean IR in the two import cohorts. No native check is run here."""
import argparse
import collections
import hashlib
import json
import re
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def classify(args):
    owners, symbols, axrows, type_refs, sources = {}, {}, {}, set(), {}
    externs, all_states = set(), {}
    modules = [json.loads(line) for line in args.ir.read_text(encoding="utf8").splitlines()]
    for m in modules:
        mod = m["module"]
        externs.update(m.get("externs",[]))
        all_states[mod] = dict(collections.Counter(r[1] for r in m["ir"]))
        for sym, equality, calls in m["ir"]:
            if sym in symbols and symbols[sym] != (equality,calls):
                raise ValueError(f"duplicate symbol with inconsistent IR: {sym} in {mod} and {owners[sym]}")
            symbols[sym] = (equality,calls)
            owners[sym] = mod
        if m["native_axioms"]:
            path = args.frozen/"src"/Path(*mod.split(".")).with_suffix(".lean")
            sources[mod] = sha(path)
            source_text = path.read_text(encoding="utf8")
        for ax, names in m["native_axioms"]:
            piece = re.fullmatch(r"Feedback\.Cube\.New35\.Forest\.(p\d{3}_\d{4})\._native\.native_decide\.ax_\d+(?:_\d+)*", ax)
            if not piece or ax in axrows:
                raise ValueError("unexpected or repeated axiom name: "+ax)
            names = set(names)
            fast = "Feedback.Cube.New35.fastPass" in names
            passed = "Feedback.Cube.New35.pass" in names
            required = {"Feedback.CubeCover.check","Feedback.Cube.NativeForest.shape"}
            if fast == passed or not required <= names:
                raise ValueError(f"review unusual native axiom type: {ax}: {sorted(names)}")
            source_piece = re.search(r"^def "+piece[1]+r"\b.*?^  ok := ([^\n]+)$",source_text,re.M|re.S)
            if not source_piece or (("fastPass_eq" in source_piece[1]) != fast):
                raise ValueError("axiom/source mismatch: "+ax)
            axrows[ax] = dict(module=mod,source_sha256=sources[mod],predicate="fastPass" if fast else "pass",constants=sorted(names))
            type_refs.update(names)
    if args.complete and (len(axrows)!=902 or len(sources)!=131):
        raise ValueError(f"expected 902/131; found {len(axrows)}/{len(sources)}")
    # Constructors and type/instance constants may have no executable project IR.
    seen, missing, module_counts, witness = set(),set(),collections.Counter(),{}
    q = collections.deque((n,"<concrete axiom type>") for n in sorted(type_refs))
    while q:
        sym, parent = q.popleft()
        if sym in seen or sym in missing:
            continue
        witness[sym] = parent
        if sym not in symbols:
            missing.add(sym)
            continue
        seen.add(sym)
        module_counts[owners[sym]] += 1
        _,calls = symbols[sym]
        # Lean may box a partial application automatically when adapting its arity.
        boxed = sym+"._boxed"
        if boxed in symbols:
            q.append((boxed,sym))
        for target in calls:
            q.append((target,sym))
    def chain(n):
        result = [n]
        while result[-1] in witness:
            result.append(witness[result[-1]])
        return list(reversed(result))
    differences = {n:dict(owner=owners[n],state=symbols[n][0],chain=chain(n))
                   for n in sorted(seen) if symbols[n][0]!="equal"}
    classification = {"complete_piece_inventory":len(axrows)==902 and len(sources)==131,
                      "ir_equality_for_reachable_project_symbols":not differences,
                      "group_count":len(sources),"piece_count":len(axrows),
                      "predicate_counts":dict(collections.Counter(r["predicate"] for r in axrows.values())),
                      "module_symbol_count":dict(sorted(module_counts.items())),
                      "project_symbols_read":len(symbols),"reachable_symbols":len(seen),
                      "project_runtime_differences":differences,
                      "reachable_ir_externs":sorted(externs&seen),
                      "all_module_symbol_states":dict(sorted(all_states.items())),
                      "external_or_nonexecutable_root_names":sorted(missing),
                      "ir_equal_symbols":sorted(n for n in seen if symbols[n][0]=="equal"),
                      "outside_root_slices":dict(collections.Counter(st for n,(st,_) in symbols.items() if n not in seen)),
                      "concrete_type_roots_by_piece":dict(sorted(axrows.items())),
                      "input_ir_sha256":sha(args.ir)}
    args.out.write_text(json.dumps(classification,indent=2)+"\n",encoding="utf8")
    print("pieces",len(axrows),"groups",len(sources),"reachable",len(seen),"reachable_diff",len(differences),"outside_names",len(missing))
    if differences:
        for s in list(differences)[:20]:
            print("  ",s,differences[s]["state"])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ir",type=Path);p.add_argument("frozen",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--complete",action="store_true")
    classify(p.parse_args())
