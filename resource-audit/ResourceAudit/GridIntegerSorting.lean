import Feedback.RationalStage
import Mathlib.Algebra.Order.Floor.Semifield

/-! Exact integer implementation of largest-remainder grid rounding.
When all scaled coordinates share a positive denominator, Euclidean
division gives each floor and its remainder. The integer comparison uses
the same input-index tie break as the real-valued filter update. -/
namespace Feedback.GridIntegerSorting
open scoped BigOperators

variable {m : ℕ}

/-- Sort by descending remainder, then ascending index. -/
def ranked (L : ℕ) (a : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).mergeSort (fun i j =>
    decide (a j % L < a i % L ∨ a j % L = a i % L ∧ i.val ≤ j.val))

def selected (D L : ℕ) (a : Fin m → ℕ) : Finset (Fin m) :=
  ((ranked L a).take (D - ∑ i, a i / L)).toFinset

def count (D L : ℕ) (a : Fin m → ℕ) (i : Fin m) : ℕ :=
  a i / L + if i ∈ selected D L a then 1 else 0

variable {D L : ℕ} {v : Fin m → ℝ} {a : Fin m → ℕ}

theorem floor_eq (hscaled : ∀ i, (D : ℝ)*v i = (a i : ℝ)/L) (i : Fin m) :
    gridFloors D v i = a i / L := by
  rw [gridFloors, hscaled i]
  exact Nat.floor_div_eq_div _ _

theorem remainder_eq (hL : 0 < L) (hscaled : ∀ i, (D : ℝ)*v i = (a i : ℝ)/L)
    (i : Fin m) : (D : ℝ)*v i - gridFloors D v i = ((a i % L : ℕ) : ℝ)/L := by
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hs : ((a i % L : ℕ) : ℝ) + L * ((a i / L : ℕ) : ℝ) = (a i : ℝ) := by
    exact_mod_cast Nat.mod_add_div (a i) L
  rw [hscaled, floor_eq hscaled]
  field_simp
  linarith

theorem ranked_eq (hL : 0 < L) (hscaled : ∀ i, (D : ℝ)*v i = (a i : ℝ)/L) :
    rankedGridIndices D v = ranked L a := by
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  unfold rankedGridIndices ranked
  dsimp only
  apply congrArg (fun compare => (List.finRange m).mergeSort compare)
  funext i j
  simp only [remainder_eq hL hscaled, div_lt_div_iff_of_pos_right hl, div_left_inj' hl.ne',
    Nat.cast_lt, Nat.cast_inj]

theorem selected_eq (hL : 0 < L) (hscaled : ∀ i, (D : ℝ)*v i = (a i : ℝ)/L) :
    roundedGridIndices D v = selected D L a := by
  simp only [roundedGridIndices, selected, ranked_eq hL hscaled, gridLeft, floor_eq hscaled]

/-- Every final coordinate, including ties, is exactly the ordinary integer calculation. -/
theorem count_eq (hL : 0 < L) (hscaled : ∀ i, (D : ℝ)*v i = (a i : ℝ)/L) (i : Fin m) :
    gridCount D v (roundedGridIndices D v) i = count D L a i := by
  rw [count, gridCount, floor_eq hscaled, selected_eq hL hscaled]

end Feedback.GridIntegerSorting
