import Feedback.Cube.DAG
import FastCubeMachine

namespace Feedback.Cube.FastBridge

/- Refer to internal definitions of the reference interpreter without introducing any
extra machine-level assumption. All exported correctness statements use the public API. -/
open Lean in
macro "origDAG% " id:ident : term =>
  pure <| mkIdent (mkPrivateNameCore `Feedback.Cube.DAG (`Feedback.Cube.DAG ++ id.getId))

def unary : DAG.Unary → FastCubeMachine.Unary
  | .neg => .neg
  | .square => .square
  | .sqrt => .sqrt
  | .positive => .positive

def binary : DAG.Binary → FastCubeMachine.Binary
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .minimum => .minimum
  | .maximum => .maximum

def instr : DAG.Instr → FastCubeMachine.Instr
  | .var i => .var i
  | .const a b => .const a b
  | .unary op i => .unary (unary op) i
  | .binary op i j => .binary (binary op) i j

structure Correspondence {α β : Type} (pack : α → β)
    (m : (origDAG% Machine) α) (n : FastCubeMachine.Machine β) : Prop where
  var : ∀ i, (((origDAG% Machine.var) m) i).map pack = n.var i
  const : ∀ a b, (((origDAG% Machine.const) m) a b).map pack = n.const a b
  one : ∀ op x, (((origDAG% Machine.unary) m) op x).map pack = n.unary (unary op) (x.map pack)
  two : ∀ op x y, (((origDAG% Machine.binary) m) op x y).map pack =
    n.binary (binary op) (x.map pack) (y.map pack)

private def refRead (xs : Array (Option α)) (i : Nat) : Option α := xs[i]?.join

private structure Match {α β : Type} (pack : α → β) (xs : Array (Option α))
    (ys : Array (Option β)) : Prop where
  size : xs.size = ys.size
  get : ∀ j, ((refRead) xs j).map pack = FastCubeMachine.read ys j

private theorem next_match {pack : α → β} {m : (origDAG% Machine) α} {n : FastCubeMachine.Machine β}
    (h : Correspondence pack m n) {xs ys} (hs : Match pack xs ys) (i : DAG.Instr) :
    ((origDAG% next) m xs i).map pack = FastCubeMachine.next n ys (instr i) := by
  cases i with
  | var j => exact h.var j
  | const a b => exact h.const a b
  | unary op j =>
    change (((origDAG% Machine.unary) m) op ((refRead) xs j)).map pack =
      n.unary (unary op) (FastCubeMachine.read ys j)
    rw [h.one, hs.get]
  | binary op j k =>
    change (((origDAG% Machine.binary) m) op ((refRead) xs j) ((refRead) xs k)).map pack =
      n.binary (binary op) (FastCubeMachine.read ys j) (FastCubeMachine.read ys k)
    rw [h.two, hs.get, hs.get]

private theorem push_match {pack : α → β} {xs ys x y}
    (hs : Match pack xs ys) (he : x.map pack = y) : Match pack (xs.push x) (ys.push y) := by
  refine ⟨by simp [hs.size], ?_⟩
  intro i
  by_cases hi : i = xs.size
  · have hj : i = ys.size := hi.trans hs.size
    simpa only [refRead, FastCubeMachine.read, Array.getElem?_push, if_pos hi, if_pos hj,
      Option.join_some] using he
  · have hj : i ≠ ys.size := fun h => hi (h.trans hs.size.symm)
    simpa only [refRead, FastCubeMachine.read, Array.getElem?_push, if_neg hi, if_neg hj] using hs.get i

private theorem exec_match {pack : α → β} {m : (origDAG% Machine) α} {n : FastCubeMachine.Machine β}
    (h : Correspondence pack m n) (code : List DAG.Instr) {xs ys} (hs : Match pack xs ys) :
    Match pack ((origDAG% exec) m code xs) (FastCubeMachine.exec n (code.map instr) ys) := by
  induction code generalizing xs ys with
  | nil => exact hs
  | cons i rest ih => exact ih <| push_match hs (next_match h hs i)

theorem output_map {pack : α → β} {m : (origDAG% Machine) α} {n : FastCubeMachine.Machine β}
    (h : Correspondence pack m n) (code : List DAG.Instr) (i : ℕ) :
    ((origDAG% output) m code i).map pack = FastCubeMachine.output n (code.map instr) i := by
  have hz : Match pack #[] #[] := ⟨rfl, fun j => by simp [refRead, FastCubeMachine.read]⟩
  exact (exec_match h code hz).get i

end Feedback.Cube.FastBridge

