import Lean.Environment
import Lean.Data.Json

open Lean

private def call (e : Expr) (head : Name) (count : Nat) : Except String (Array Expr) := do
  let args := e.getAppArgs
  if e.getAppFn.constName? != some head || args.size != count then
    throw s!"expected {head}/{count}; found {e.getAppFn.constName?}/{args.size}"
  return args

private def natLiteral (e : Expr) : Except String Nat := do
  if let .lit (.natVal i) := e then return i
  throw s!"expected an explicit natural number, found {e.getAppFn.constName?}"

private def integer (e : Expr) : Except String Nat := do
  let a ← call e `OfNat.ofNat 3
  if a[0]!.constName? != some `Int then throw "a noninteger endpoint"
  if a[2]!.getAppFn.constName? != some `instOfNat then throw "unexpected Int literal instance"
  natLiteral a[1]!

private def decode (type : Expr) : Except String Json := do
  let top ← call type `Eq 3
  if top[0]!.constName? != some `Bool || top[2]!.constName? != some `Bool.true then
    throw "outer predicate does not assert a true Bool"
  let dec ← call top[1]! `Decidable.decide 2
  if dec[1]!.getAppFn.constName? != some `instDecidableEqBool then
    throw s!"unexpected Bool equality instance {dec[1]!.getAppFn.constName?}"
  let eq ← call dec[0]! `Eq 3
  if eq[0]!.constName? != some `Bool || eq[2]!.constName? != some `Bool.true then
    throw "inner predicate does not assert a true Bool"
  let c ← call eq[1]! `Feedback.CubeCover.check 5
  if c[0]!.constName? != some `Unit then throw "unexpected trace type"
  let some mode := c[1]!.constName? | throw "predicate is not a named method"
  let some br := c[2]!.constName? | throw "missing branch constructor"
  let box ← call c[3]! `Feedback.CubeCover.Box.mk 3
  let mut endpoints := #[]
  for v in box do
    let interval ← call v `Feedback.CubeCover.Interval.mk 2
    endpoints := endpoints.push (← integer interval[0]!)
    endpoints := endpoints.push (← integer interval[1]!)
  let tree ← call c[4]! `Feedback.Cube.NativeForest.shape 1
  let .lit (.strVal word) := tree[0]! | throw "expected literal shape"
  return Json.arr #[toJson mode.toString,toJson br.toString,toJson endpoints,toJson word]

unsafe def main : List String → IO Unit
  | [table, output] => do
    let out ← IO.FS.Handle.mk output .write
    for row in ← IO.FS.lines table do
      let [mod,earlier,_] := row.splitOn "\t" | throw (IO.userError "incorrect row")
      unless mod.startsWith "Feedback35.Cube.Forest.Group" do continue
      let (md,_) ← readModuleData earlier
      for c in md.constants do
        if let .axiomInfo ax := c then
          if ax.name.toString.contains "._native.native_decide.ax_" then
            match decode ax.type with
            | .ok fields => out.putStrLn (Json.arr #[toJson ax.name.toString, fields]).compress
            | .error why => throw (IO.userError s!"{ax.name}: {why}")
    out.flush
  | _ => throw (IO.userError "usage: ExtractGoals.lean pairs.tsv goal-values.jsonl")
