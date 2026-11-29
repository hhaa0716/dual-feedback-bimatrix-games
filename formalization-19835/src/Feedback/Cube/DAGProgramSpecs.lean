import Feedback.Cube.DAG
import Lean.Elab.Term

namespace Feedback.Cube.DAG

/-- A program with its one-time syntactic certificate. -/
structure Program (e : Expr (Fin 3)) where
  code : List Instr
  result : ℕ
  correct : expand code result = some e


private def v0 : Instr := .var 0
private def v1 : Instr := .var 1
private def v2 : Instr := .var 2

open Lean Elab Term in
private def intLit (s : String) : TermElabM Lean.Expr := do
  let some i := s.toInt? | throwError "Expected signed integer, found {s}"
  return match i with
    | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)

open Lean Elab Term in
private def idxLit (s : String) (size : Nat) : TermElabM Lean.Expr := do
  let some i := s.toNat? | throwError "Expected register index, found {s}"
  if i ≥ size then throwError "Register {i} has not been assigned at instruction {size}"
  return mkRawNatLit i

open Lean Elab Term in
/- The literal expander only builds ordinary constructors. An independent
kernel proof compares the expanded program with the actual mathematical AST. -/
elab "dagCode% " data:str : term => do
  let mut ops : Array Lean.Expr := #[]
  for token in data.getString.splitOn "|" do
    let [mode,a,b] := token.splitOn " " | throwError "Malformed instruction {token}"
    let op ← match mode with
      | "v" => match a with
        | "0" => pure (Lean.mkConst ``v0)
        | "1" => pure (Lean.mkConst ``v1)
        | "2" => pure (Lean.mkConst ``v2)
        | _ => throwError "Invalid coordinate {a}"
      | "c" => pure (mkApp2 (Lean.mkConst ``Instr.const) (← intLit a) (← intLit b))
      | "n" | "s" | "r" | "p" =>
        let kind := match mode with
          | "n" => ``Unary.neg | "s" => ``Unary.square | "r" => ``Unary.sqrt | _ => ``Unary.positive
        pure (mkApp2 (Lean.mkConst ``Instr.unary) (Lean.mkConst kind) (← idxLit a ops.size))
      | "+" | "-" | "*" | "/" | "m" | "M" =>
        let kind := match mode with
          | "+" => ``Binary.add | "-" => ``Binary.sub | "*" => ``Binary.mul
          | "/" => ``Binary.div | "m" => ``Binary.minimum | _ => ``Binary.maximum
        pure (mkApp3 (Lean.mkConst ``Instr.binary) (Lean.mkConst kind)
          (← idxLit a ops.size) (← idxLit b ops.size))
      | _ => throwError "Invalid instruction {mode}"
    ops := ops.push op
  let ty := Lean.mkConst ``Instr
  let cons := mkApp (Lean.mkConst ``List.cons [Level.zero]) ty
  return ops.foldr (fun instr rest => mkApp2 cons instr rest)
    (mkApp (Lean.mkConst ``List.nil [Level.zero]) ty)

end Feedback.Cube.DAG
