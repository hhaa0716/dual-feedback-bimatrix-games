import Feedback.ApproximatePrimitives
import Mathlib.Algebra.BigOperators.Fin

/-! Metered signed-integer operations and materialized arrays of results.
Bookkeeping uses natural numbers; ticks count the mathematical kernel's
integer instructions according to ApproximatePrimitives.cost. -/
namespace Feedback.ApproximateMeter
open ApproximatePrimitives

structure Charged (α : Type) where
  value : α
  ticks : ℕ
  deriving Repr

def op (o : Op) (x y : ℤ) : Charged ℤ := ⟨eval o x y, cost o x y⟩

@[simp] theorem op_value (o : Op) (x y : ℤ) : (op o x y).value = eval o x y := rfl
@[simp] theorem op_ticks (o : Op) (x y : ℤ) : (op o x y).ticks = cost o x y := rfl

/-- Form the vector of complete results once, then project the two fields.
Every supplied metered computation is evaluated once per index. -/
def vector {n : ℕ} (f : Fin n → Charged ℤ) : Charged (Vector ℤ n) :=
  let calls := Vector.ofFn f
  ⟨calls.map Charged.value, (calls.map Charged.ticks).toList.sum⟩

@[simp] theorem vector_value {n : ℕ} (f : Fin n → Charged ℤ) (i : Fin n) :
    (vector f).value[i] = (f i).value := by
  change ((Vector.ofFn f).map Charged.value)[i.val] = (f i).value
  simp

theorem vector_ticks {n : ℕ} (f : Fin n → Charged ℤ) :
    (vector f).ticks = ∑ i, (f i).ticks := by
  simp only [vector,Vector.map_ofFn,Vector.toList_ofFn,List.sum_ofFn,Function.comp_apply]

theorem vector_ticks_le {n : ℕ} (f : Fin n → Charged ℤ) (c : ℕ)
    (hf : ∀ i, (f i).ticks ≤ c) : (vector f).ticks ≤ n*c := by
  rw [vector_ticks]
  calc
    _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum (fun i _ => hf i)
    _ = _ := by simp

end Feedback.ApproximateMeter
