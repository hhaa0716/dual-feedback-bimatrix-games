import Feedback35.GameBridge
import New35.MixedOutput

/-! Public statement for the exact LP solver at 3967/20000.
The bridge identifies precisely which failed-run exclusion is sufficient. -/
open scoped BigOperators

namespace Feedback.New35
open AlgorithmExit FilterAlgorithm RationalGateOutput

abbrev accuracy : ℚ := 3967/20000

/-- The exact rational solver returns a pair of probability vectors, and all
unilateral real mixed deviations have gain at most 3967/20000. -/
def Result {m n : ℕ} [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℚ) : Prop :=
  ∃ (x : Fin m → ℚ) (y : Fin n → ℚ),
    PaperAlgorithm.paperOutput R C Clock.long accuracy = some (lit x, lit y) ∧
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = 1 ∧
    (∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * ∑ j, (y j : ℝ) * (R i j : ℝ)) -
      (∑ i, (x i : ℝ) * ∑ j, (y j : ℝ) * (R i j : ℝ)) ≤ 3967/20000) ∧
    (∀ q : Fin n → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 →
      (∑ j, q j * ∑ i, (x i : ℝ) * (C i j : ℝ)) -
      (∑ j, (y j : ℝ) * ∑ i, (x i : ℝ) * (C i j : ℝ)) ≤ 3967/20000)

theorem result_of_certified {m n : ℕ} [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℚ)
    (h : PaperAlgorithm.Certified R C accuracy (PaperAlgorithm.paperOutput R C Clock.long accuracy)) :
    Result R C := by
  have output := mixed_of_certified R C accuracy _ h
  rw [show (accuracy : ℝ) = (3967/20000 : ℝ) by norm_num [accuracy]] at output
  exact output

/-- This implication is conditional on ruling out the genuine failed run.
It does not discharge that analytic condition. -/
theorem result_of_exclusion (exclude : Update35Game.ExcludeRunAt (3967/20000))
    {m n : ℕ} [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    Result R C := by
  apply result_of_certified
  apply Update35Game.all_rational_of_exclusion _ (by norm_num [accuracy])
    (by norm_num [accuracy]) R C hR hC
  simpa [accuracy] using exclude

#print axioms result_of_exclusion
end Feedback.New35
