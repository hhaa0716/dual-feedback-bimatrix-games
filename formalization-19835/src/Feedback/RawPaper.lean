import Feedback.RawVolterra
import Feedback.PaperMoments
import Feedback.PaperGateMass

/-! The raw Volterra comparison and the two moment comparisons on a single
trajectory, using the actual buffered gate and a measurable best column. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun

variable {m n : ℕ} [Nonempty (Fin n)] {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

omit [Nonempty (Fin n)] in
theorem paper_source_means_eq :
    timeMean c.S (sourceMass c z (momentGate c z)) = timeMean c.S (paperSourceMass c z) ∧
    timeMean c.S (sourceSlopeMass c z (momentGate c z)) = timeMean c.S (paperSourceSlopeMass c z) := by
  exact ⟨rfl,rfl⟩

/-- Actual filters, gate and selector in the raw, pre-decoupling estimate.
This supplies the first time inequality for either paper schedule. -/
theorem paper_raw_separated (hm : 0 < m) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    0 ≤ timeMean c.S (rawVolterraIntegrand c z (momentGate c z) pick) +
      clipA s * timeMean c.S (paperSourceMass c z) +
      clipB s * timeMean c.S (paperSourceSlopeMass c z) +
      timeMean c.S (initialIntegrand c z (momentGate c z)) + 6*c.mu := by
  rw [← (paper_source_means_eq c z).1, ← (paper_source_means_eq c z).2]
  exact rawVolterra_separated c z hm hs hs' hv _ (momentGate_measurable c z hs hs')
    (momentGate_range c z) (fun t _ => paperGate_sum_le c _ t) pick hpick

/-- On the same actual run, for a measurable future best column, replace both
affine source losses by their moments and bound the realized preheat cost. -/
theorem best_column_raw_moments (hm : 0 < m) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (hv : s < value) (hA : 0 ≤ clipA s) (hB : 0 ≤ clipB s) :
    ∃ pick : ℝ → Fin n, Measurable pick ∧
      (∀ t, WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) =
          WeightedTest.base z.C (physicalCenter c z t) (pick t)) ∧
      0 < timeMean c.S (rawVolterraIntegrand c z (momentGate c z) pick) +
        clipA s * timeMean c.S (paperFirstMoment c z) +
        clipB s * timeMean c.S (paperSecondMoment c z) +
        (12*clipA s + 24*clipB s)*(ErrorLedger.h₀ c + ErrorLedger.h₁) +
        6*c.mu + 1/10^20 := by
  obtain ⟨pick,hp,hbest⟩ := exists_measurable_best_column c z
  refine ⟨pick,hp,hbest,?_⟩
  have hx := paper_raw_separated c z hm hs hs' hv pick hp
  obtain ⟨h₁,h₂⟩ := paper_source_moment_bounds c z hs hs'
  rw [mean_initialIntegrand] at hx
  have hi := initialLoss_lt c z hs hs' _ (momentGate_measurable c z hs hs') (momentGate_range c z)
  linarith only [hx,hi,mul_le_mul_of_nonneg_left h₁ hA,mul_le_mul_of_nonneg_left h₂ hB]

end Feedback.MatrixRun
