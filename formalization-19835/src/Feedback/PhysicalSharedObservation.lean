import Feedback.PhysicalSharedBank
import Feedback.DecouplingGame

/-! The observer-first expression at the end of Step 3 equals the signed
source-first bank. The row and column use the same later selected action. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun
open Decoupling
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def observedSourceScore (pick : ℝ → Fin n) (t τ : ℝ) : ℝ :=
  sourceRowKernel c z t τ * (payoffScale s * heldRowSignal c z (fun i => z.R i (pick t)) τ) +
    paperYSourceKernel c z t τ * (payoffScale s * heldRowSignal c z (fun i => z.C i (pick t)) τ)

theorem observedSourceScore_eq_bank (pick : ℝ → Fin n) (t τ : ℝ) :
    observedSourceScore c z pick t τ = (∑ i : Fin c.K, physicalSignedSource c z pick i t τ)/c.K :=
  sourceKernel_score_eq c z t τ _ _

/-- The signed causal Fubini step includes the same endpoint convention for
the source feedback as the original finite matrix trajectory. -/
theorem observed_source_mean_eq (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (fun t => ∫ τ in (0:ℝ)..t, observedSourceScore c z pick t τ) =
      timeMean c.S (physicalRawBank c z pick) := by
  simp_rw [observedSourceScore_eq_bank]
  exact physical_raw_swap c z hs hs' pick hpick

/-- The observer-first score with both genuine source kernels and both
original payoff matrices, after replacing all finite scale cells. -/
theorem observed_shared_mean [Nonempty (Fin m)] [Nonempty (Fin n)]
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (second : ReferenceOutputs c z)
    (failed : ReferenceFails c z second) (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (fun t => ∫ τ in (0:ℝ)..t, observedSourceScore c z pick t τ) ≤
      timeMean c.S (physicalContinuum c z second) +
        132*ErrorLedger.rootTerm c + 24*ErrorLedger.h₀ c + 297/(c.K:ℝ) := by
  simp_rw [observedSourceScore_eq_bank]
  exact bank_observed_shared_mean c z hs hs' second failed pick hpick

end Feedback.MatrixRun
