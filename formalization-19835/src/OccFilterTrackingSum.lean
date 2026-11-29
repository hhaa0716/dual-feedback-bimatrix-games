import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace Feedback.OccFilter

/-- At grid time `n`, delay zero reads the preceding cell `n-1`. -/
def geomSum (p : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range n, p * (1-p)^d * u (n-1-d)

theorem geomSum_zero (p : ℝ) (u : ℕ → ℝ) : geomSum p u 0 = 0 := by
  simp [geomSum]

theorem geomSum_succ (p : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    geomSum p u (n+1) = (1-p) * geomSum p u n + p * u n := by
  unfold geomSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show n - (i + 1) = n - 1 - i by omega, pow_succ]
  ring

theorem geomSum_nonneg {p : ℝ} {u : ℕ → ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (n : ℕ) : 0 ≤ geomSum p u n := by
  induction n with
  | zero => rw [geomSum_zero]
  | succ n ih =>
    rw [geomSum_succ]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) ih) (mul_nonneg hp (hu n))

theorem geomSum_le {p R : ℝ} {u : ℕ → ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hR : 0 ≤ R)
    (hu : ∀ i, u i ≤ R) (n : ℕ) : geomSum p u n ≤ R := by
  induction n with
  | zero => simpa [geomSum_zero] using hR
  | succ n ih =>
    rw [geomSum_succ]
    calc
      _ ≤ (1-p) * R + p * R :=
        add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp1))
          (mul_le_mul_of_nonneg_left (hu n) hp)
      _ = R := by ring

end Feedback.OccFilter
