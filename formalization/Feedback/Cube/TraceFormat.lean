import Feedback.Cube.Cover
import Lean.Elab.Term

namespace Feedback.CubeCover

/-- Compute the number of leaves and the largest signed integer recorded there. -/
def statistics : Trace ℤ → ℕ × ℤ
  | .leaf x => (1, x)
  | .split _ l r =>
      let a := statistics l
      let b := statistics r
      (a.1 + b.1, max a.2 b.2)

theorem check_of_statistics (t : Trace ℤ) (br : Branch) (b : Box) (limit : ℤ)
    (h : (statistics t).2 ≤ limit) :
    check (fun _ _ q => decide (q ≤ limit)) br b t = true := by
  induction t generalizing b with
  | leaf record => exact decide_eq_true h
  | split a l r ihl ihr =>
    exact Bool.and_eq_true_iff.mpr
      ⟨ihl (b.left a) ((le_max_left _ _).trans h), ihr (b.right a) ((le_max_right _ _).trans h)⟩

/-- Each packet has its literal signed endpoints, together with a kernel-checked
summary. Internal nodes combine the two summaries without a second traversal. -/
structure RecordedPiece where
  tree : Trace ℤ
  count : ℕ
  worst : ℤ
  correct : statistics tree = (count, worst)

def RecordedPiece.merge (axis : Axis) (l r : RecordedPiece) : RecordedPiece where
  tree := .split axis l.tree r.tree
  count := l.count + r.count
  worst := max l.worst r.worst
  correct := by simp [statistics, l.correct, r.correct]

open Lean Elab Term

/-- Build a literal trace from comma-separated postfix tokens. An axis consumes two
subtrees, with its left subtree earlier in the stream. A signed numeral is a leaf.
This elaborator only constructs ordinary applications of the tree constructors. -/
elab "tracePacket% " data:str : term => do
  let ty := Lean.mkConst ``Int
  let leaf := mkApp (Lean.mkConst ``Trace.leaf) ty
  let splitTree := mkApp (Lean.mkConst ``Trace.split) ty
  let mut stack : List Expr := []
  for token in data.getString.splitOn "," do
    let axis := match token with
      | "z" => some ``Axis.z
      | "u" => some ``Axis.u
      | "v" => some ``Axis.v
      | _ => none
    match axis, stack with
    | some a, right :: left :: tail =>
      stack := mkApp3 splitTree (Lean.mkConst a) left right :: tail
    | some _, _ => throwError "Split is missing its operands"
    | none, _ =>
      let some i := token.toInt? | throwError "Invalid signed integer {token}"
      let value := match i with
        | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
        | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)
      stack := mkApp leaf value :: stack
  match stack with
  | [result] => return result
  | _ => throwError "Input does not encode exactly one complete binary tree"

end Feedback.CubeCover
