import Feedback.HeadEnvelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact centered first and second terms of the head reduction. -/
noncomputable section
namespace Feedback.HeadEnvelope
open MeasureTheory Set

theorem length_times_mean (c : ℝ → ℝ) :
    L*headMean c = ∫ x in (0:ℝ)..L, c x := by unfold headMean L; ring

private theorem linear_zero : (∫ x in (0:ℝ)..L, (1/3-x)) = 0 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1/3:ℝ)) (g := fun x : ℝ => x)
    intervalIntegrable_const (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  unfold L
  ring

/-- The affine zero-mean correction can be centered at any buffer slope z. -/
theorem tilt_center (z : ℝ) {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 L) :
    (∫ x in (0:ℝ)..L, (1/3-x)*(c x-z)) = -pairing (deviation c) (fun x => 1/3-x) := by
  have hl : Continuous (fun x : ℝ => 1/3-x) := continuous_const.sub continuous_id
  have ha : IntervalIntegrable (deviation c) volume 0 L := intervalIntegrable_const.sub hc
  have he : (fun x : ℝ => (1/3-x)*(c x-z)) =
      fun x => (headMean c-z)*(1/3-x) - deviation c x*(1/3-x) := by
    funext x; unfold deviation; ring
  rw [he, intervalIntegral.integral_sub ((hl.intervalIntegrable ..).const_mul _)
      (ha.mul_continuousOn hl.continuousOn),
    intervalIntegral.integral_const_mul (headMean c-z), linear_zero, mul_zero, zero_sub]
  rfl

theorem head_linear_term {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 L)
    (f u v z : ℝ) (hm : headMean c = u) :
    (∫ x in (0:ℝ)..L, c x*(3*f/4-9*f/8*x) -
        ((3*f/4)*(1/2-3*x/2))*(c x-z)) - (f*u+v)/8 = (f*u-v)/8 := by
  have hl : Continuous (fun x : ℝ => 1/3-x) := continuous_const.sub continuous_id
  have e : (fun x : ℝ => c x*(3*f/4-9*f/8*x) - ((3*f/4)*(1/2-3*x/2))*(c x-z)) =
      fun x => (3*f/8)*c x+(9*f*z/8)*(1/3-x) := by funext x; ring
  rw [e, intervalIntegral.integral_add (hc.const_mul _) ((hl.intervalIntegrable ..).const_mul _),
    intervalIntegral.integral_const_mul (3*f/8), intervalIntegral.integral_const_mul (9*f*z/8),
    linear_zero, ← length_times_mean, hm]
  unfold L
  ring

/-- In particular adding B times the true second moment leaves the coefficient
3f(1/5−B)/4 in front of exactly the variance used to select the bin. -/
theorem second_raw_eq {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 L)
    (h₂ : IntervalIntegrable (fun x => c x^2) volume 0 L) :
    (∫ x in (0:ℝ)..L, c x^2) = L*(headMean c)^2+energy (deviation c) := by
  let u := headMean c
  have he : (fun x => deviation c x ^ 2) =
      fun x => (c x^2-(2*u)*c x)+u^2 := by funext x; change (u-c x)^2 = _; ring
  unfold energy
  rw [he, intervalIntegral.integral_add (h₂.sub (hc.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h₂ (hc.const_mul _), intervalIntegral.integral_const_mul (2*u),
    intervalIntegral.integral_const, smul_eq_mul, ← length_times_mean c]
  dsimp only [u]
  ring

end Feedback.HeadEnvelope
