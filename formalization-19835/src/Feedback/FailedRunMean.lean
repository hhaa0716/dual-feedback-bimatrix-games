import Feedback.RawPreprocess

/-! The pre-decoupling necessary condition for a failed finite run. -/
noncomputable section
open MeasureTheory
open scoped Interval
namespace Feedback.MatrixRun
variable {m n : ℕ} [Nonempty (Fin n)] {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem failed_run_mean (hm : 0 < m) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (hv : s < value) (hA : 0 ≤ clipA s) (hB : 0 ≤ clipB s) :
    ∃ pick : ℝ → Fin n, Measurable pick ∧
      (∀ t, WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)) =
        WeightedTest.base z.C (physicalCenter c z t) (pick t)) ∧
      0 < timeMean c.S (fun t => ∫ v in (0:ℝ)..t, observedRawKernelScore c z pick t v) +
        (clipA s-1/4)*timeMean c.S (paperFirstMoment c z) +
        (clipB s-1/5)*timeMean c.S (paperSecondMoment c z) +
        (12*clipA s+24*clipB s)*(ErrorLedger.h₀ c+ErrorLedger.h₁) +
        6*c.mu + 99*ErrorLedger.h₀ c + 56*ErrorLedger.h₁ +
        264*ErrorLedger.rootTerm c + 1/10^20 := by
  obtain ⟨pick,hp,hbest,h⟩ := best_column_raw_moments c z hm hs hs' hv hA hB
  refine ⟨pick,hp,hbest,?_⟩
  linarith only [h,raw_to_observed_moments c z hs hs' pick hp hbest]

end Feedback.MatrixRun
