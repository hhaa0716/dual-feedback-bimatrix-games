import Feedback.FiniteAlternative
import Feedback.Model

/-! The endpoint rows of the fixed-row LP are actual pure deviations in a
finite zero-sum matrix. Infeasibility for mixtures of columns implies existence
of one distribution on endpoint rows which separates every pure column.
The result also checks any other maximin optimizer, without tie breaking. -/
noncomputable section
open scoped BigOperators

namespace Feedback

/-- Row payoffs on each column, the current row payoff, and its column regret. -/
def endpointMatrix {m n : ℕ} (p : ℝ) (R : Fin m → Fin n → ℝ)
    (base gap : Fin n → ℝ) : Fin m ⊕ Fin m → Fin n → ℝ
  | .inl i, j => (1-p)*(R i j-base j)+p*gap j
  | .inr i, j => p*(R i j-base j)+(1-p)*gap j

def endpointCert {m : ℕ} (x : Fin m ⊕ Fin m → ℝ) (hx : x ∈ stdSimplex ℝ _) :
    DualWeights m where
  low i := x (.inl i)
  high i := x (.inr i)
  low_nonneg i := hx.1 _
  high_nonneg i := hx.1 _
  mass := by
    rw [Finset.sum_add_distrib]
    simpa [Fintype.sum_sum_type] using hx.2

def endpointPrimalFails {m n : ℕ} (p b : ℝ) (R : Fin m → Fin n → ℝ)
    (base gap : Fin n → ℝ) : Prop :=
  ¬ ∃ y : Fin n → ℝ, isRowMix y ∧
      ∀ i : Fin m ⊕ Fin m, ∑ j, endpointMatrix p R base gap i j * y j ≤ b

theorem exists_dual_of_endpoint_failure {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (p b : ℝ) (R : Fin m → Fin n → ℝ) (base gap : Fin n → ℝ)
    (failure : endpointPrimalFails p b R base gap) :
    ∃ π : DualWeights m, ∀ j, b < dualScore p π (fun i => R i j) (base j) (gap j) := by
  obtain ⟨x,hx,h⟩ := rowCertificate (endpointMatrix p R base gap) b failure
  refine ⟨endpointCert x hx, fun j => ?_⟩
  simpa [dualScore, endpointCert, endpointMatrix, Fintype.sum_sum_type,
    Finset.sum_add_distrib] using h j

/-- Every dual optimizer works: the two optimality assumptions express that
its advertised value is feasible and no competing distribution beats it. -/
theorem every_optimal_endpoint_cert {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (p b v : ℝ) (R : Fin m → Fin n → ℝ) (base gap : Fin n → ℝ)
    (failure : endpointPrimalFails p b R base gap) (π : DualWeights m)
    (feasible : ∀ j, v ≤ dualScore p π (fun i => R i j) (base j) (gap j))
    (optimal : ∀ π' : DualWeights m, ∃ j, dualScore p π' (fun i => R i j) (base j) (gap j) ≤ v) :
    ∀ j, b < dualScore p π (fun i => R i j) (base j) (gap j) := by
  obtain ⟨π',h⟩ := exists_dual_of_endpoint_failure p b R base gap failure
  obtain ⟨j,hj⟩ := optimal π'
  exact fun k => ((h j).trans_le hj).trans_le (feasible k)

/-- A failed second LP supplies a single weight for the entire feedback
table. The row mixture x may itself have been selected from an earlier LP. -/
theorem common_halfplane_of_endpoint_failure {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (p b : ℝ) (x : Fin m → ℝ) (R C : Fin m → Fin n → ℝ) (best : Fin n)
    (hp0 : 0 < p) (hp1 : p ≤ 1/2) (hx : isRowMix x)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (failure : endpointPrimalFails p b R (fun j => rowPay x (fun i => R i j))
      (fun j => rowPay x (fun i => C i best) - rowPay x (fun i => C i j))) :
    ∃ η : ℝ, p ≤ η ∧ η ≤ 1-p ∧ ∀ j, (1-η)*rowPay x (fun i => R i j)
        + η*rowPay x (fun i => C i j) < 1-b := by
  obtain ⟨π,hπ⟩ := exists_dual_of_endpoint_failure p b R _ _ failure
  obtain ⟨hl,hu⟩ := dualWeight_bounds p π hp1
  exact ⟨dualWeight p π, hl, hu, dual_halfplane p b π x R C best hp0 hp1 hx hR hC hπ⟩

end Feedback
