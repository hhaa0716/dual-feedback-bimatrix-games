import Lean.Compiler.IR.CompilerM
import Lean.Util.FoldConsts
import Lean.Data.Json

open Lean
open Lean.IR

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

deriving instance BEq for Lean.IR.Expr
deriving instance BEq for Lean.IR.Param
deriving instance BEq for Lean.IR.FnBody, Lean.IR.Alt
deriving instance BEq for Lean.IR.DeclInfo
deriving instance BEq for Lean.IR.Decl

private partial def callees (body : FnBody) (names : NameSet) : NameSet :=
  match body with
  | .vdecl _ _ expression rest =>
    match expression with
    | .fap name _ | .pap name _ => callees rest (names.insert name)
    | _ => callees rest names
  | .jdecl _ _ value rest => callees rest (callees value names)
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
    | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest => callees rest names
  | .case _ _ _ branches =>
    branches.foldl (fun acc branch => match branch with
      | .ctor _ next | .default next => callees next acc) names
  | .ret _ | .jmp _ _ | .unreachable => names

private def direct (d : Decl) : List String :=
  match d with
  | .fdecl _ _ _ body _ => ((callees body {}).toList.map Name.toString).mergeSort
  | .extern .. => []

private unsafe def irEntries (md : ModuleData) : Array Decl := Id.run do
  for (ext, entries) in md.entries do
    if ext == declMapExt.name then
      return unsafeCast entries
  return #[]

private unsafe def auditModule (mod oldPath newPath : String) (out : IO.FS.Handle) : IO Unit := do
  let (old, _) ← readModuleData oldPath
  let newData ← if newPath == "-" then pure (default : ModuleData)
    else if newPath == oldPath then pure old else Prod.fst <$> readModuleData newPath
  if old.isModule || newData.isModule then
    throw <| IO.userError s!"modern split IR module requires companion verification: {mod}"
  let earlier := irEntries old
  let later := irEntries newData
  let mut index : Std.HashMap Name Decl := {}
  for d in later do index := index.insert d.name d
  let mut entries := #[]
  for d in earlier do
    let state := match index[d.name]? with
      | none => "absent"
      | some d' => if d == d' then "equal" else "changed"
    entries := entries.push <| Json.arr #[toJson d.name.toString, toJson state, toJson (direct d)]
  let mut axioms := #[]
  for c in old.constants do
    if let .axiomInfo ax := c then
      if ax.name.toString.contains "._native.native_decide.ax_" then
        axioms := axioms.push <| Json.arr #[toJson ax.name.toString, toJson (ax.type.getUsedConstants.map Name.toString)]
  out.putStrLn <| (Json.mkObj [("module",toJson mod), ("old_count",toJson earlier.size),
    ("externs", toJson ((earlier.filter Decl.isExtern).map fun d => d.name.toString)),
    ("new_count",toJson later.size), ("ir",Json.arr entries), ("native_axioms",Json.arr axioms)]).compress
  out.flush

unsafe def main : List String → IO Unit
  | [spec, dest] => do
    let out ← IO.FS.Handle.mk dest .write
    for line in ← IO.FS.lines spec do
      match line.splitOn "\t" with
      | [mod, a, b] => auditModule mod a b out
      | _ => throw <| IO.userError s!"invalid source pair: {line}"
  | _ => throw (IO.userError "usage: CompareIR.lean pairs.tsv report.jsonl")
