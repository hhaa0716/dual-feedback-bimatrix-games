import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! Executable signed-integer operations and the abstract schoolbook bit-cost
model used for the approximate oracle. Charges measure the operands presented
at each instruction. The unit of cost absorbs fixed implementation constants. -/

namespace Feedback.ApproximatePrimitives

inductive Op where
  | add | sub | mul | le | lt | eq | maximum | floorDiv | ceilDiv
  deriving DecidableEq, Repr

/-- Comparisons return an integer flag. The two quotient operations implement
the indicated directed rounding on the domain of positive divisors. -/
def eval (op : Op) (x y : ℤ) : ℤ :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .le => if x ≤ y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .eq => if x = y then 1 else 0
  | .maximum => max x y
  | .floorDiv => x / y
  | .ceilDiv => -((-x) / y)

theorem eval_floorDiv (x y : ℤ) (hy : 0 < y) :
    eval .floorDiv x y = ⌊(x : ℚ) / y⌋ := by
  lift y to ℕ using hy.le
  simpa only [eval, Int.cast_natCast] using (Rat.floor_intCast_div_natCast x y).symm

theorem eval_ceilDiv (x y : ℤ) (hy : 0 < y) :
    eval .ceilDiv x y = ⌈(x : ℚ) / y⌉ := by
  lift y to ℕ using hy.le
  simpa only [eval, Int.cast_natCast] using (Rat.ceil_intCast_div_natCast x y).symm

/-- One sign/control bit plus the binary length of the unsigned magnitude.
In particular zero occupies one bit. -/
def bits (x : ℤ) : ℕ := x.natAbs.size + 1

/-- Linear charges for add/subtract and comparison, quadratic charges for
schoolbook signed multiplication and division, with both operands padded to
the greater signed width. -/
def cost (op : Op) (x y : ℤ) : ℕ :=
  let width := max (bits x) (bits y)
  match op with
  | .mul | .floorDiv | .ceilDiv => width ^ 2
  | _ => width

theorem bitsBound (x : ℤ) (B : ℕ) (hx : x.natAbs ≤ 2 ^ B) :
    bits x ≤ B + 2 := by
  have h := Nat.size_le_size hx
  rw [Nat.size_pow] at h
  exact Nat.succ_le_succ h

theorem costBound (op : Op) (x y : ℤ) (B : ℕ)
    (hx : x.natAbs ≤ 2 ^ B) (hy : y.natAbs ≤ 2 ^ B) :
    cost op x y ≤ (B + 2) ^ 2 := by
  have width := max_le (bitsBound x B hx) (bitsBound y B hy)
  have linear : B + 2 ≤ (B + 2) ^ 2 := by nlinarith
  have quadratic := Nat.pow_le_pow_left width 2
  cases op <;> first | exact quadratic | exact width.trans linear

theorem costBound_of_abs (op : Op) (x y : ℤ) (B : ℕ)
    (hx : |x| ≤ (2 : ℤ) ^ B) (hy : |y| ≤ (2 : ℤ) ^ B) :
    cost op x y ≤ (B + 2) ^ 2 := by
  have bound (a : ℤ) (h : |a| ≤ (2 : ℤ) ^ B) : a.natAbs ≤ 2 ^ B := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  exact costBound op x y B (bound x hx) (bound y hy)

structure Instruction where
  op : Op
  x : ℤ
  y : ℤ
  deriving Repr

def Instruction.result (a : Instruction) : ℤ := eval a.op a.x a.y

def Instruction.charge (a : Instruction) : ℕ := cost a.op a.x a.y

def traceCost : List Instruction → ℕ
  | [] => 0
  | a :: rest => a.charge + traceCost rest

theorem traceCost_append (first second : List Instruction) :
    traceCost (first ++ second) = traceCost first + traceCost second := by
  induction first with
  | nil => simp [traceCost]
  | cons a tail ih => simp [traceCost, ih, Nat.add_assoc]

theorem traceCostBound (trace : List Instruction) (B : ℕ)
    (inputs : ∀ a ∈ trace, a.x.natAbs ≤ 2 ^ B ∧ a.y.natAbs ≤ 2 ^ B) :
    traceCost trace ≤ trace.length * (B + 2) ^ 2 := by
  induction trace with
  | nil => simp [traceCost]
  | cons a tail ih =>
    obtain ⟨hx, hy⟩ := inputs a (by simp)
    have rest := ih (fun b hb => inputs b (List.mem_cons_of_mem _ hb))
    simpa only [traceCost, Instruction.charge, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (costBound a.op a.x a.y B hx hy) rest

end Feedback.ApproximatePrimitives
