import Feedback.AlgorithmRun

/-! Feed the actual reference optimizer from a failed algorithm run into
the source-time support comparison. The returned column is the one chosen
by the fixed solver at its own first-dual feedback. -/
noncomputable section
namespace Feedback.FilterAlgorithm
open WeightedTest

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℝ) (solve : Selector R C) (c : Clock)
    (s : ℝ) (anchor : Fin m → ℝ)

#check FilterAlgorithm.failedRun_feedback
#check FilterAlgorithm.failed_reference

/-- This dependent function has exactly the ReferenceOutputs type of the
physical support module for the failedRun in the theorem below. -/
def referenceAt (t : Fin c.T) :=
  let x := center R C solve c s anchor t.val
  let q := feedbackRow s (solve s x).π
  solve (1/5) q

theorem referenceAt_fails (t : Fin c.T) (hfail : ¬ Pass R C solve c s anchor t.val) :
    let q := feedbackRow s (solve s (center R C solve c s anchor t.val)).π
    let y := (referenceAt R C solve c s anchor t).y
    s*(4/5)/(1-s) < psi (1/5) (rowRegret R q y) (colRegret C q y) := by
  let q := feedbackRow s (solve s (center R C solve c s anchor t.val)).π
  let sol := solve (1/5) q
  let b := s*(1-1/5)/(1-s)
  have hv : b < sol.value := lt_of_not_ge (fun h => hfail (Or.inr (Or.inr h)))
  have hf : b < psi (1/5) (rowRegret R q sol.y) (colRegret C q sol.y) := by
    apply lt_of_not_ge
    intro hp
    exact (not_le.mpr hv) (sol.value_le_of_feasible sol.y_mix
      ((psi_le_iff_all_endpoint_rows (by norm_num) (by norm_num) R C q sol.y sol.y_mix b).mp hp))
  change s*(4/5)/(1-s) < psi (1/5) (rowRegret R q sol.y) (colRegret C q sol.y)
  simpa only [b, show (1-1/5 : ℝ) = 4/5 by norm_num] using hf

/-- Definitional form of MatrixRun.ReferenceFails with the explicit
referenceAt selector, avoiding any dependence on the analytic modules. -/
theorem failedRun_referenceOutputs (hm : 0 < m) (hs : 0 < s) (hh : s ≤ 1/2) (value : ℝ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1)
    (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) (ha : isRowMix anchor)
    (security : ∀ j, value ≤ base R anchor j)
    (hfail : ∀ t < c.T, ¬ Pass R C solve c s anchor t) :
    let z := failedRun R C solve c s anchor hm hs hh value hR hC ha security hfail
    let second : ∀ t : Fin c.T, let q := feedbackRow s (z.firstDual t.val)
      EndpointSaddle (1/5) z.R (base z.R q) (gap z.C q) := referenceAt R C solve c s anchor
    ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      s*(4/5)/(1-s) < psi (1/5) (rowRegret z.R q (second i).y) (colRegret z.C q (second i).y) :=
  fun i => referenceAt_fails R C solve c s anchor i (hfail i.val i.isLt)

#print axioms failedRun_referenceOutputs

end Feedback.FilterAlgorithm
