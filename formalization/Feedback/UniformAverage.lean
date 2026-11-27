import Feedback.Failure
import Feedback.ErrorLedger

/-! A uniform upper enclosure is applied to the integrable corrected physical
score. No integrability or continuity of a supplied interval upper bound is
required, even on boundaries where the chosen variance bin can change. -/
noncomputable section
namespace Feedback.UniformAverage
open MeasureTheory Set

theorem mean_cap {S M : ℝ} {F : ℝ → ℝ} (hS : 0 < S)
    (hi : IntervalIntegrable F volume 0 S) (h : ∀ t ∈ Icc 0 S, F t ≤ M) :
    timeMean S F ≤ M := by
  have hh := intervalIntegral.integral_mono_on hS.le hi
    (intervalIntegrable_const (a := 0) (b := S) (c := M)) h
  unfold timeMean
  apply (div_le_iff₀ hS).mpr
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm S M] using hh

/-- This exact integer is the least negative endpoint of the common threshold
used by the recomputation of the five-branch certificate. -/
theorem endpoint_margin : ((-1099512 : ℤ) : ℝ)/2^40 ≤ -(1/10^6 : ℝ) := by norm_num

theorem ledger_margin :
    ErrorLedger.total .long (ErrorLedger.rootTerm .long) + (1/10^10 : ℝ) < 1/10^6 := by
  linarith only [ErrorLedger.long_time]

theorem contradiction {S e : ℝ} {F : ℝ → ℝ} (hS : 0 < S)
    (hi : IntervalIntegrable F volume 0 S)
    (cap : ∀ t ∈ Icc 0 S, F t ≤ ((-1099512 : ℤ) : ℝ)/2^40)
    (pos : 0 ≤ timeMean S F + e) (margin : e < 1/10^6) : False := by
  linarith only [mean_cap hS hi cap, endpoint_margin, pos, margin]

end Feedback.UniformAverage

