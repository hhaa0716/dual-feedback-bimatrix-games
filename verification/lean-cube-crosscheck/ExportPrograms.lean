import Feedback.Cube.LeafCheck
open Feedback.Cube

structure Nodes where
  lines : Array String := #[]
  ids : Std.HashMap String Nat := {}

def intern (line : String) : StateM Nodes Nat := do
  let s ← get
  if let some i := s.ids[line]? then return i
  let i := s.lines.size
  set (⟨s.lines.push line, s.ids.insert line i⟩ : Nodes)
  return i

def encode : Expr (Fin 3) → StateM Nodes Nat
  | .var i => intern s!"v {i.val} 0"
  | .const a b => intern s!"c {a} {b}"
  | .add a b => do intern s!"+ {← encode a} {← encode b}"
  | .sub a b => do intern s!"- {← encode a} {← encode b}"
  | .mul a b => do intern s!"* {← encode a} {← encode b}"
  | .div a b => do intern s!"/ {← encode a} {← encode b}"
  | .minimum a b => do intern s!"m {← encode a} {← encode b}"
  | .maximum a b => do intern s!"M {← encode a} {← encode b}"
  | .square a => do intern s!"s {← encode a} 0"
  | .sqrt a => do intern s!"r {← encode a} 0"
  | .positive a => do intern s!"p {← encode a} 0"
  | .neg a => do intern s!"n {← encode a} 0"

def emitProgram (h : IO.FS.Handle) (name : String) (e : Expr (Fin 3)) : IO Unit := do
  let (result, s) := (encode e).run {}
  h.putStrLn s!"{name} {s.lines.size} {result}"
  for line in s.lines do h.putStrLn line

def main (args : List String) : IO Unit := do
  let [dest] := args | throw <| IO.userError "Expected one output path"
  let h ← IO.FS.Handle.mk dest .write
  let z : Expr (Fin 3) := .var 0
  let u : Expr (Fin 3) := .var 1
  let v : Expr (Fin 3) := .var 2
  let f := Elementary.gateE z
  let a := HeadTail.endpointA f u v
  let b := HeadTail.endpointB f u v
  emitProgram h "A" a
  emitProgram h "B" b
  emitProgram h "fallback" (Gain.fallbackE z u v)
  emitProgram h "cap" (Gain.varianceCapE u)
  for j in [0:4] do
    let ev := match j with
      | 0 => BranchExpr.lowVariance
      | 1 => Expr.minimum BranchExpr.lowVariance (Elementary.smallVarianceE u v)
      | 2 => BranchExpr.transitionVariance
      | _ => BranchExpr.highVariance
    for k in [0:3] do
      let mode : HeadTail.TrapezoidMode := match k with
        | 0 => .full | 1 => .nonnegative | _ => .nonpositive
      let ht := HeadTail.withTrapezoid f u v (mode.term a b)
      emitProgram h s!"base_{j}_{k}" (Elementary.baseE z u v ht ev)
    for i in List.finRange 6 do
      emitProgram h s!"gain_{j}_{i.val}" (Gain.binGainE z u v ev i)
