import Feedback.Kernel
import Feedback.Matrix
import Feedback.Clip
import Feedback.ErrorLedger
import Feedback.Failure
import Mathlib.MeasureTheory.Function.Floor

/-! Initial-cell loss for the clipped dual slope of the actual finite run. -/
noncomputable section
open MeasureTheory Set
namespace Feedback.MatrixRun

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- At the right endpoint of the time horizon use the last cell. -/
def heldSlope (t : ℝ) : ℝ :=
  clipSlope s (z.rawSlope (min ⌊t / c.h⌋₊ (c.T-1)))

theorem heldSlope_measurable : Measurable (heldSlope c z) := by
  let f (i : ℕ) := clipSlope s (z.rawSlope (min i (c.T-1)))
  exact (measurable_from_nat (f := f)).comp ((measurable_id.div_const c.h).nat_floor)

theorem heldSlope_range (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (t : ℝ) :
    heldSlope c z t ∈ Icc 0 4 := by
  obtain ⟨lo, hi⟩ := clipSlope_mem (c := z.rawSlope (min ⌊t / c.h⌋₊ (c.T-1))) hs hs'
  exact ⟨le_trans (by norm_num) lo, hi.trans (clip_parameters hs hs').2.2.2⟩

/-- The exact nonnegative-kernel clipping loss, integrated over the first
preheat cells and averaged over the whole horizon. -/
def initialLoss (g : Fin c.K → ℝ → ℝ) : ℝ :=
  payoffScale s * (1-s) * (3/20) *
    ((∫ t in Ioc 0 c.S, ∫ τ in Ioc 0 (c.h*(window c.h (c.H-1):ℝ)),
      feedbackKernel (heldSlope c z) g (fun k => (1/64:ℝ)^k.val) t τ) / c.S)

def initialIntegrand (g : Fin c.K → ℝ → ℝ) (t : ℝ) : ℝ :=
  (payoffScale s * (1-s) * (3/20)) *
    ∫ τ in Ioc 0 (c.h*(window c.h (c.H-1):ℝ)),
      feedbackKernel (heldSlope c z) g (fun k => (1/64:ℝ)^k.val) t τ

theorem mean_initialIntegrand (g : Fin c.K → ℝ → ℝ) :
    timeMean c.S (initialIntegrand c z g) = initialLoss c z g := by
  unfold timeMean initialIntegrand initialLoss
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le c.S_pos.le,
    mul_div_assoc]

theorem initialLoss_lt (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hgM : ∀ k, Measurable (g k))
    (hg : ∀ k t, g k t ∈ Icc 0 3) : initialLoss c z g < (1:ℝ)/10^20 :=
  paper_schedule_preheat c (heldSlope_measurable c z) hgM (heldSlope_range c z hs hs') hg
    (fun _ => by positivity) (by linarith) hs'

/-- Appendix C's last strict comparison for the long clock. Given the
analytic reduction for this very run and the cube enclosure, no separate
numerical error bound or uniform initial-slope hypothesis is needed. -/
theorem final_comparison
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h
      (39703/200000) value)
    (g : Fin Clock.long.K → ℝ → ℝ) (hgM : ∀ k, Measurable (g k))
    (hg : ∀ k t, g k t ∈ Icc 0 3) (H : CubePoint → ℝ)
    (d : AnalyticEstimates H Clock.long.S (clipA (39703/200000)) (clipB (39703/200000))
        (ErrorLedger.total .long (ErrorLedger.rootTerm .long)))
    (hinit : d.preheat = initialIntegrand .long run g)
    (hcert : ∀ p, H p ≤ -(1/1000000:ℝ)) : False := by
  have hwarm : timeMean Clock.long.S d.preheat ≤ initialLoss .long run g := by
    rw [hinit, mean_initialIntegrand]
  apply failure_excluded_at_published_margin ⟨d, hwarm⟩ hcert
  have hin := initialLoss_lt .long run (by norm_num) (by norm_num) g hgM hg
  linarith only [hin, ErrorLedger.long_time]

end Feedback.MatrixRun
