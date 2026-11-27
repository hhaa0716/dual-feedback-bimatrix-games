import Feedback.ApproximateCube
import NativeForest.Full

/-! # The two-player bimatrix game guarantee

The input matrices give the payoffs of the row and column player respectively.
The solver returns rational strategies. Deviating players may use real probabilities.
-/
open scoped BigOperators

namespace Feedback.MainTheorem
open AlgorithmExit RationalGateOutput

private theorem mixed_gain {d : ℕ} (w a : Fin d → ℝ) (b ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hpure : ∀ i, a i - b ≤ ε) :
    (∑ i, w i * a i) - b ≤ ε := by
  apply sub_le_iff_le_add.mpr
  calc
    (∑ i, w i * a i) ≤ ∑ i, w i * (ε + b) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hpure i)) (hw i)
    _ = ε + b := by rw [← Finset.sum_mul, hsum, one_mul]

/-- For every pair of nonempty finite action sets and every rational payoff table
in the unit interval, `solve` returns probability vectors. Neither player's
expected payoff can improve by more than 39703/200000 under a unilateral deviation. -/
theorem solve_mixed_deviations {m n : ℕ} [NeZero m] [NeZero n]
    (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ),
      ApproximateRun.solve ⟨R, C, hR, hC⟩ = some (x, y) ∧
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = 1 ∧
      (∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∑ i, p i * ∑ j, (y j : ℝ) * (R i j : ℝ)) -
        (∑ i, (x i : ℝ) * ∑ j, (y j : ℝ) * (R i j : ℝ)) ≤ 39703/200000) ∧
      (∀ q : Fin n → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 →
        (∑ j, q j * ∑ i, (x i : ℝ) * (C i j : ℝ)) -
        (∑ j, (y j : ℝ) * ∑ i, (x i : ℝ) * (C i j : ℝ)) ≤ 39703/200000) := by
  obtain ⟨x, y, hsolve, heqm, _, _⟩ :=
    ApproximateRun.all_games_of_cube Cube.NativeForest.full_cube R C hR hC
  have hreal := (eqm_cast_iff _ R C x y).mpr heqm
  rw [show ((39703/200000 : ℚ) : ℝ) = 39703/200000 by norm_num] at hreal
  refine ⟨x, y, hsolve, heqm.1.1, heqm.1.2, heqm.2.1.1, heqm.2.1.2, ?_, ?_⟩
  · intro p hp hpSum
    exact mixed_gain p _ _ _ hp hpSum hreal.2.2.1
  · intro q hq hqSum
    exact mixed_gain q _ _ _ hq hqSum hreal.2.2.2

end Feedback.MainTheorem
