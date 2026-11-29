import Feedback.PhysicalShared
import Feedback.PhysicalFubini

/-! Observer-first signed-bank estimate, without relying on any conclusion
about the preceding convolution-kernel decoupling. -/
open MeasureTheory
open scoped Interval
namespace Feedback.MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem bank_observed_shared_mean [Nonempty (Fin m)] [Nonempty (Fin n)]
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (second : ReferenceOutputs c z)
    (failed : ReferenceFails c z second) (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (fun t => ∫ τ in (0:ℝ)..t,
      (∑ i : Fin c.K, physicalSignedSource c z pick i t τ)/c.K) ≤
      timeMean c.S (physicalContinuum c z second) +
        132*ErrorLedger.rootTerm c + 24*ErrorLedger.h₀ c + 297/(c.K:ℝ) := by
  rw [physical_raw_swap c z hs hs' pick hpick]
  exact physical_shared_mean c z hs hs' second failed pick hpick

end Feedback.MatrixRun
