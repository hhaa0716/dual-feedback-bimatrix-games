import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# From a weighted separation estimate to the cube criterion

The input interface exposes the estimates needed from the Volterra reduction,
the two moment estimates, the common-weight comparison, the pointwise profile
bound and the error ledger. No assertion about a game or C++ certificate is
made by this interface. The integral is Lebesgue integration on actual time.
-/
namespace Feedback

open MeasureTheory Set
open scoped Interval

/-- Normalized time integral, used only for positive horizons below. -/
noncomputable def timeMean (S : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..S, f t) / S

abbrev CubePoint := {v : Fin 3 → ℝ // ∀ i, 1 / 4 ≤ v i ∧ v i ≤ 4}

private theorem timeMean_const {S : ℝ} (hS : 0 < S) (c : ℝ) :
    timeMean S (fun _ => c) = c := by
  simp [timeMean, intervalIntegral.integral_const, smul_eq_mul, hS.ne', mul_div_cancel_left₀]

private theorem timeMean_mono {S : ℝ} (hS : 0 < S) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 S) (hg : IntervalIntegrable g volume 0 S)
    (hfg : ∀ t ∈ Icc 0 S, f t ≤ g t) : timeMean S f ≤ timeMean S g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hS.le hf hg hfg) hS.le

private theorem timeMean_add {S : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 S) (hg : IntervalIntegrable g volume 0 S) :
    timeMean S (fun t => f t + g t) = timeMean S f + timeMean S g := by
  simp only [timeMean, intervalIntegral.integral_add hf hg, add_div]

private theorem timeMean_sub {S : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 S) (hg : IntervalIntegrable g volume 0 S) :
    timeMean S (fun t => f t - g t) = timeMean S f - timeMean S g := by
  simp only [timeMean, intervalIntegral.integral_sub hf hg, sub_div]

private theorem timeMean_scale (S a : ℝ) (f : ℝ → ℝ) :
    timeMean S (fun t => a * f t) = a * timeMean S f := by
  simp [timeMean, mul_div_assoc]

/-- Quantities in the analytic comparison. The signed potential is placed on
    the right of the envelope inequality; an upper bound on its mean suffices. -/
structure AnalyticEstimates (H : CubePoint → ℝ) (S A B Etime : ℝ) where
  state : ℝ → CubePoint
  raw : ℝ → ℝ
  mass : ℝ → ℝ
  slopeMass : ℝ → ℝ
  preheat : ℝ → ℝ
  firstMoment : ℝ → ℝ
  secondMoment : ℝ → ℝ
  relaxed : ℝ → ℝ
  gain : ℝ → ℝ
  potential : ℝ → ℝ
  boundary : ℝ
  baseError : ℝ
  supportError : ℝ
  potentialError : ℝ
  horizon_pos : 0 < S
  A_nonneg : 0 ≤ A
  B_nonneg : 0 ≤ B
  /-- Raw time-integrated separation, before replacing the two source
      masses by moments or replacing a feedback by its common support. -/
  separated :
    0 ≤ timeMean S raw + A * timeMean S mass + B * timeMean S slopeMass +
      timeMean S preheat + baseError
  mass_le : timeMean S mass ≤ timeMean S firstMoment + 12 * boundary
  slopeMass_le : timeMean S slopeMass ≤ timeMean S secondMoment + 24 * boundary
  shared : timeMean S raw ≤ timeMean S relaxed - timeMean S gain + supportError
  potential_le : timeMean S potential ≤ potentialError
  budget : baseError + supportError + potentialError + (12*A + 24*B)*boundary ≤ Etime
  relaxed_int : IntervalIntegrable relaxed volume 0 S
  gain_int : IntervalIntegrable gain volume 0 S
  first_int : IntervalIntegrable firstMoment volume 0 S
  second_int : IntervalIntegrable secondMoment volume 0 S
  potential_int : IntervalIntegrable potential volume 0 S
  /-- The pointwise head/tail estimate for the common-weight relaxation.
      The signed potential is removed before applying the envelope. -/
  envelope : ∀ t ∈ Icc 0 S,
    relaxed t - gain t + A * firstMoment t + B * secondMoment t
      ≤ H (state t) + potential t

/-- Separate the estimate on the first cells from the Volterra, profile,
and tracking estimates. This allows the concrete kernel to supply it. -/
structure FailureInputs (H : CubePoint → ℝ) (S A B Etime Einit : ℝ)
    extends AnalyticEstimates H S A B Etime where
  warm : timeMean S preheat ≤ Einit

/-- Every uniform upper bound on the cube must allow the raw separation
    inequality. Integrability or continuity of the envelope is unnecessary. -/
theorem failure_uniform_bound {H : CubePoint → ℝ} {S A B Etime Einit C : ℝ}
    (d : FailureInputs H S A B Etime Einit) (hC : ∀ p, H p ≤ C) :
    -(Etime + Einit) ≤ C := by
  have hiA := d.first_int.const_mul A
  have hiB := d.second_int.const_mul B
  have hL := ((d.relaxed_int.sub d.gain_int).add hiA).add hiB
  have hcI : IntervalIntegrable (fun _ : ℝ => C) volume 0 S := intervalIntegrable_const
  have hcomp := timeMean_mono d.horizon_pos hL (hcI.add d.potential_int)
    (fun t ht => (d.envelope t ht).trans (add_le_add (hC (d.state t)) le_rfl))
  change timeMean S (fun t => d.relaxed t - d.gain t + A * d.firstMoment t +
    B * d.secondMoment t) ≤ timeMean S (fun t => C + d.potential t) at hcomp
  rw [timeMean_add ((d.relaxed_int.sub d.gain_int).add hiA) hiB,
    timeMean_add (d.relaxed_int.sub d.gain_int) hiA, timeMean_sub d.relaxed_int d.gain_int,
    timeMean_scale, timeMean_scale, timeMean_add hcI d.potential_int,
    timeMean_const d.horizon_pos] at hcomp
  have hm1 := mul_le_mul_of_nonneg_left d.mass_le d.A_nonneg
  have hm2 := mul_le_mul_of_nonneg_left d.slopeMass_le d.B_nonneg
  linarith only [hcomp, hm1, hm2, d.shared, d.separated, d.warm, d.potential_le, d.budget]

/-- The necessary condition in §4. Boundedness follows in particular from
    any certified uniform upper bound. -/
theorem failure_cube_sup {H : CubePoint → ℝ} {S A B Etime Einit : ℝ}
    (d : FailureInputs H S A B Etime Einit) (hb : BddAbove (Set.range H)) :
    -(Etime + Einit) ≤ sSup (Set.range H) :=
  failure_uniform_bound d (fun p => le_csSup hb ⟨p, rfl⟩)

/-- Final comparison for the 0.198515 run. The external certificate and
    time-error ledger appear as explicit rational inequalities. -/
theorem failure_excluded_at_published_margin {H : CubePoint → ℝ} {S A B Etime Einit : ℝ}
    (d : FailureInputs H S A B Etime Einit)
    (hcert : ∀ p, H p ≤ -(1 / 1000000 : ℝ))
    (herr : Etime + Einit ≤ (5473 / 100000000000 : ℝ)) : False := by
  have h := failure_uniform_bound d hcert
  linarith only [h, herr]

/-- Completion of the square behind the tail comparison in Appendix C.5.
    The two functions are the centered cutoff profile and the slope fluctuation. -/
theorem tail_square_pointwise (b e w γ : ℝ) (hγ : 0 < γ) :
    w*b*e - 2*γ*e^2 ≤ (w^2/(8*γ))*b^2 := by
  have h := sq_nonneg (w*b-4*γ*e)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < 8*γ)]
  nlinarith only [h]

/-- On unit tail coordinates this gives the integrated inequality of C.5.
    Adding a constant to the cutoff profile costs nothing because the
    fluctuation has zero mean. The proof works for any positive horizon. -/
theorem tail_square_mean {S γ : ℝ} (hS : 0 < S) (hγ : 0 < γ)
    (b e : ℝ → ℝ) (w c : ℝ)
    (hbe : IntervalIntegrable (fun t => b t * e t) volume 0 S)
    (he : IntervalIntegrable e volume 0 S)
    (hb2 : IntervalIntegrable (fun t => b t ^ 2) volume 0 S)
    (he2 : IntervalIntegrable (fun t => e t ^ 2) volume 0 S)
    (h0 : timeMean S e = 0) :
    w * timeMean S (fun t => (b t + c)*e t) - 2*γ*timeMean S (fun t => e t^2) ≤
      w^2/(8*γ)*timeMean S (fun t => b t^2) := by
  have hpoint := timeMean_mono hS ((hbe.const_mul w).sub (he2.const_mul (2*γ)))
    (hb2.const_mul (w^2/(8*γ))) (by
      intro t _
      change w*(b t*e t)-2*γ*e t^2 ≤ w^2/(8*γ)*b t^2
      simpa only [mul_assoc] using tail_square_pointwise (b t) (e t) w γ hγ)
  have hMean : timeMean S (fun t => (b t+c)*e t) = timeMean S (fun t => b t * e t) := by
    simp_rw [add_mul]
    rw [timeMean_add hbe (he.const_mul c), timeMean_scale, h0, mul_zero, add_zero]
  change timeMean S (fun t => w*(b t * e t) - (2*γ)*e t^2) ≤
    timeMean S (fun t => (w^2/(8*γ))*b t^2) at hpoint
  rw [timeMean_sub (hbe.const_mul w) (he2.const_mul (2*γ)), timeMean_scale,
    timeMean_scale, timeMean_scale] at hpoint
  rw [hMean]
  exact hpoint

end Feedback
