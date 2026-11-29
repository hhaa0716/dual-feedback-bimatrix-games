import Feedback.EndpointLP
import Feedback.Minimax

/-! The fixed-center LP returns one primal column distribution and one dual
endpoint distribution. Testing its single primal output suffices: if some
endpoint at that output exceeds the threshold, the same dual optimizer
strictly separates every column. -/

noncomputable section
open scoped BigOperators

namespace Feedback

/-- A paired LP solution, with its standard primal and dual inequalities. -/
structure EndpointSaddle {m n : ℕ} (p : ℝ) (R : Fin m → Fin n → ℝ)
    (base gap : Fin n → ℝ) where
  π : DualWeights m
  y : Fin n → ℝ
  y_mix : isRowMix y
  value : ℝ
  primal : ∀ k, ∑ j, endpointMatrix p R base gap k j * y j ≤ value
  dual : ∀ j, value ≤ dualScore p π (fun i => R i j) (base j) (gap j)

theorem endpoint_saddle_exists {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (p : ℝ) (R : Fin m → Fin n → ℝ) (base gap : Fin n → ℝ) :
    Nonempty (EndpointSaddle p R base gap) := by
  obtain ⟨x, hx, y, hy, v, hprimal, hdual⟩ :=
    Minimax.exists_saddle (endpointMatrix p R base gap)
  refine ⟨⟨endpointCert x hx, y, hy, v, hprimal, fun j => ?_⟩⟩
  simpa [dualScore, endpointCert, endpointMatrix, Fintype.sum_sum_type,
    Finset.sum_add_distrib] using hdual j

variable {m n : ℕ} {p t : ℝ} {R : Fin m → Fin n → ℝ} {base gap : Fin n → ℝ}

/-- The same dual weights returned by the LP work for all pure columns. -/
theorem EndpointSaddle.strict_of_output_failure (sol : EndpointSaddle p R base gap)
    (failed : ¬ ∀ k, ∑ j, endpointMatrix p R base gap k j * sol.y j ≤ t) :
    ∀ j, t < dualScore p sol.π (fun i => R i j) (base j) (gap j) := by
  have h : t < sol.value :=
    lt_of_not_ge (fun hv => failed (fun k => (sol.primal k).trans hv))
  exact fun j => h.trans_le (sol.dual j)

/-- Evaluate the same bilinear form in the two orders. -/
theorem endpoint_bilinear {y : Fin n → ℝ} (π : DualWeights m) :
    (∑ j, y j * dualScore p π (fun i => R i j) (base j) (gap j)) =
      (∑ i, (π.low i * (∑ j, endpointMatrix p R base gap (.inl i) j * y j) +
        π.high i * (∑ j, endpointMatrix p R base gap (.inr i) j * y j))) := by
  simp only [dualScore, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [endpointMatrix]
  ring

/-- Weak duality for any trial column, using the two inequalities of the
finite saddle. This identifies its reported value with the minimum threshold
at which a mixed column can pass. -/
theorem EndpointSaddle.value_le_of_feasible (sol : EndpointSaddle p R base gap)
    {y : Fin n → ℝ} (hy : isRowMix y)
    (h : ∀ k, ∑ j, endpointMatrix p R base gap k j * y j ≤ t) :
    sol.value ≤ t := by
  calc
    sol.value = ∑ j, y j * sol.value := by rw [← Finset.sum_mul, hy.2, one_mul]
    _ ≤ ∑ j, y j * dualScore p sol.π (fun i => R i j) (base j) (gap j) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (sol.dual j) (hy.1 j))
    _ = _ := endpoint_bilinear sol.π
    _ ≤ ∑ i, (sol.π.low i + sol.π.high i) * t := Finset.sum_le_sum (fun i _ => by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h (.inl i)) (sol.π.low_nonneg i))
        (mul_le_mul_of_nonneg_left (h (.inr i)) (sol.π.high_nonneg i)))
    _ = t := by rw [← Finset.sum_mul, sol.π.mass, one_mul]

theorem EndpointSaddle.output_feasible_iff (sol : EndpointSaddle p R base gap) :
    (∀ k, ∑ j, endpointMatrix p R base gap k j * sol.y j ≤ t) ↔ sol.value ≤ t :=
  ⟨sol.value_le_of_feasible sol.y_mix, fun h k => (sol.primal k).trans h⟩

theorem EndpointSaddle.global_failure_iff (sol : EndpointSaddle p R base gap) :
    endpointPrimalFails p t R base gap ↔ t < sol.value := by
  constructor
  · intro failed
    exact lt_of_not_ge (fun h => failed ⟨sol.y, sol.y_mix, sol.output_feasible_iff.mpr h⟩)
  · intro h ⟨y, hy, hs⟩
    exact (not_le.mpr h) (sol.value_le_of_feasible hy hs)

end Feedback
