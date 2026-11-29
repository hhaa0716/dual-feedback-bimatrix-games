import Feedback.PaperAlgorithm

/-! The real mixed-deviation interpretation of an output of the exact rational
algorithm, for any rational tolerance. -/

open scoped BigOperators

namespace Feedback.New35
open AlgorithmExit RationalGateOutput

private theorem average_gain {d : ℕ} (w a : Fin d → ℝ) (b ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hpure : ∀ i, a i - b ≤ ε) :
    (∑ i, w i * a i) - b ≤ ε := by
  apply sub_le_iff_le_add.mpr
  calc
    (∑ i, w i * a i) ≤ ∑ i, w i * (ε + b) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hpure i)) (hw i)
    _ = ε + b := by rw [← Finset.sum_mul, hsum, one_mul]

theorem mixed_of_certified {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℚ) (s : ℚ)
    (out : Option ((Fin m → ℝ) × (Fin n → ℝ))) (h : PaperAlgorithm.Certified R C s out) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ),
      out = some (lit x, lit y) ∧
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = 1 ∧
      (∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∑ i, p i * ∑ j, (y j : ℝ) * (R i j : ℝ)) -
        (∑ i, (x i : ℝ) * ∑ j, (y j : ℝ) * (R i j : ℝ)) ≤ (s : ℝ)) ∧
      (∀ q : Fin n → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 →
        (∑ j, q j * ∑ i, (x i : ℝ) * (C i j : ℝ)) -
        (∑ j, (y j : ℝ) * ∑ i, (x i : ℝ) * (C i j : ℝ)) ≤ (s : ℝ)) := by
  obtain ⟨x, y, hout, heqm, _, _⟩ := h
  have hreal := (eqm_cast_iff s R C x y).mpr heqm
  refine ⟨x, y, hout, heqm.1.1, heqm.1.2, heqm.2.1.1, heqm.2.1.2, ?_, ?_⟩
  · intro p hp hpSum
    exact average_gain p _ _ _ hp hpSum hreal.2.2.1
  · intro q hq hqSum
    exact average_gain q _ _ _ hq hqSum hreal.2.2.2

end Feedback.New35
