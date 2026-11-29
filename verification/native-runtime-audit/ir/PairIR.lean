import Lean.Compiler.IR.CompilerM
import Lean.Data.Json

open Lean Lean.IR

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

deriving instance BEq for Lean.IR.Expr
deriving instance BEq for Lean.IR.Param
deriving instance BEq for Lean.IR.FnBody, Lean.IR.Alt
deriving instance BEq for Lean.IR.DeclInfo
deriving instance BEq for Lean.IR.Decl

/-- Remove only global application target labels, retaining their order in a separate list. -/
private partial def strip (b : FnBody) : StateM (Array Name) FnBody := do
  match b with
  | .vdecl i t e k =>
    let e' ← match e with
      | .fap f xs => do modify (·.push f); pure (.fap .anonymous xs)
      | .pap f xs => do modify (·.push f); pure (.pap .anonymous xs)
      | _ => pure e
    return .vdecl i t e' (← strip k)
  | .jdecl j xs v k => return .jdecl j xs (← strip v) (← strip k)
  | .set v i y k => return .set v i y (← strip k)
  | .setTag v i k => return .setTag v i (← strip k)
  | .uset v i y k => return .uset v i y (← strip k)
  | .sset v i o y t k => return .sset v i o y t (← strip k)
  | .inc v n c p k => return .inc v n c p (← strip k)
  | .dec v n c p k => return .dec v n c p (← strip k)
  | .del v k => return .del v (← strip k)
  | .case t v ty cs =>
    let cs' ← cs.mapM fun c => match c with
      | .ctor i k => return .ctor i (← strip k)
      | .default k => return .default (← strip k)
    return .case t v ty cs'
  | _ => return b

private def structureOf (d : Decl) : Decl × Array Name :=
  match d with
  | .extern .. => (d, #[])
  | .fdecl _ ps t b i =>
    let (b', targets) := (strip b).run #[]
    (.fdecl .anonymous ps t b' i, targets)

private unsafe def appendObject (m : Std.HashMap Name Decl) (path : String) : IO (Std.HashMap Name Decl) := do
  if path == "-" then return m
  let (md, _) ← readModuleData path
  if md.isModule then throw <| IO.userError "new module system requires a separate .ir reader"
  for (key, contents) in md.entries do
    if key == declMapExt.name then
      let ds := unsafeCast (β := Array Decl) contents
      return ds.foldl (fun acc d => acc.insert d.name d) m
  return m

unsafe def main : List String → IO Unit
  | [spec, rootFile, reportFile] => do
    let mut old : Std.HashMap Name Decl := {}
    let mut new : Std.HashMap Name Decl := {}
    for row in ← IO.FS.lines spec do
      let [mod,oldPath,newPath] := row.splitOn "\t" | throw <| IO.userError "bad input row"
      if !mod.startsWith "Feedback35.Cube.Forest.Group" then
        old ← appendObject old oldPath
        new ← appendObject new newPath
    let mut work : Array (Name × Name) := #[]
    for sym in ← IO.FS.lines rootFile do
      work := work.push (sym.toName,sym.toName)
    let mut seen : Std.HashSet (Name × Name) := {}
    let mut changed := #[]
    let mut externalNames := #[]
    let mut renamings := #[]
    while work.size > 0 do
      let p := work.back!
      work := work.pop
      if seen.contains p then continue
      seen := seen.insert p
      let a := p.1
      let b := p.2
      let pair := Json.arr #[toJson a.toString, toJson b.toString]
      match old[a]?, new[b]? with
      | none, none =>
        if a == b then externalNames := externalNames.push (toJson a.toString)
        else changed := changed.push (Json.arr #[toJson "unresolved external",pair])
      | some x, some y =>
        let (mx, tx) := structureOf x
        let (my, ty) := structureOf y
        if mx != my || tx.size != ty.size then
          changed := changed.push (Json.arr #[toJson "IR structure mismatch",pair])
        else
          if a != b then renamings := renamings.push pair
          for i in [:tx.size] do work := work.push (tx[i]!, ty[i]!)
          let ax := Name.str a "_boxed"
          let bx := Name.str b "_boxed"
          if old.contains ax || new.contains bx then work := work.push (ax,bx)
      | _, _ => changed := changed.push (Json.arr #[toJson "missing counterpart",pair])
    IO.FS.writeFile reportFile <| (Json.mkObj [
      ("visited_pairs",toJson seen.size),("renamed_equivalent_ir",Json.arr renamings),
      ("external_targets",Json.arr externalNames),("diffs",Json.arr changed)]).compress ++ "\n"
    IO.println s!"visited {seen.size}, external {externalNames.size}, equivalent renamings {renamings.size}, differences {changed.size}"
  | _ => throw <| IO.userError "usage: PairIR.lean pairs.tsv roots.txt output.json"
