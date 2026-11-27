import Feedback.FilterConvolution
import Feedback.Moments

/-! Source-time integrals at a fixed observation time in Appendix C.3. -/
open MeasureTheory Set
open scoped Interval

namespace Feedback

/-- The physical-time convolution and the integrating-factor solution are the
same filter, including their initialization. -/
theorem filterConvolution_eq_expFilter (α b : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    filterConvolution α b a t = expFilter α b a t := by
  unfold filterConvolution expFilter
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro τ _
  dsimp only [impulse]
  rw [show -α * (t - τ) = -α * t + α * τ by ring, Real.exp_add]
  ring

/-- At fixed observation time the gates are scalars. The kernel is zero on
the diagonal, which does not change its source-time integral. -/
theorem kernel_integral_against {K : ℕ} (a : ℝ → ℝ) (g : Fin K → ℝ → ℝ)
    (α : Fin K → ℝ) {t : ℝ} (ht : 0 ≤ t) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 t) :
    (∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ * q τ) =
      a t / K * ∑ k, g k t * ∫ τ in (0:ℝ)..t, impulse (α k) τ t * q τ := by
  have hi (k : Fin K) : IntervalIntegrable (fun τ => impulse (α k) τ t * q τ) volume 0 t :=
    hq.continuousOn_mul (by unfold impulse; fun_prop)
  calc
    _ = ∫ τ in (0:ℝ)..t, (a t / K) * ∑ k, g k t * (impulse (α k) τ t * q τ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro τ hτ
      simp only [feedbackKernel, if_pos hτ.2, mul_assoc, Finset.sum_mul]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun k _ => (hi k).const_mul (g k t))]
      simp_rw [intervalIntegral.integral_const_mul]

/-- Forcing with the constant one has branch mass at most one. Forcing
with the nonconstant loss itself is bounded by the full filter, since the
omitted initial contribution is nonnegative. No regularity of the gates is
needed for this fixed-time statement. -/
theorem kernel_source_time_bounds {K : ℕ} {a : ℝ → ℝ} {g : Fin K → ℝ → ℝ}
    (α initial : Fin K → ℝ) (hb : ∀ k, 0 ≤ initial k)
    {t : ℝ} (ht : 0 ≤ t) (hat : 0 ≤ a t) (hg : ∀ k, 0 ≤ g k t)
    (ha : IntervalIntegrable a volume 0 t) :
    (∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ) ≤ a t / K * ∑ k, g k t ∧
    (∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ * a τ) ≤
      a t / K * ∑ k, g k t * expFilter (α k) (initial k) a t := by
  have hp : 0 ≤ a t / K := div_nonneg hat (Nat.cast_nonneg _)
  constructor
  · have h := kernel_integral_against a g α ht
      (q := fun _ => (1:ℝ)) (by simp)
    simp only [mul_one] at h
    rw [h]
    apply mul_le_mul_of_nonneg_left _ hp
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_of_le_one_right (hg k)
    have hrev := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t)
      (impulse (α k) 0) t
    simp only [sub_self, sub_zero] at hrev
    simpa only [impulse, sub_zero] using
      hrev.le.trans ((impulse_mass (α k) 0 t).le.trans (sub_le_self _ (Real.exp_pos _).le))
  · rw [kernel_integral_against a g α ht ha]
    apply mul_le_mul_of_nonneg_left _ hp
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (hg k)
    rw [← filterConvolution_eq_expFilter, filterConvolution]
    exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hb k))

/-- The affine loss from the column-separation inequality can be integrated
in one step, for every bounded measurable forcing in the paper's range. -/
theorem kernel_source_affine_loss {K : ℕ} {a : ℝ → ℝ} {g : Fin K → ℝ → ℝ}
    (α initial : Fin K → ℝ) (hb : ∀ k, 0 ≤ initial k)
    (haM : Measurable a) (ha : ∀ τ, a τ ∈ Icc 0 4)
    {t : ℝ} (ht : 0 ≤ t) (hg : ∀ k, 0 ≤ g k t)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ τ in (0:ℝ)..t, feedbackKernel a g α t τ * (A + B * a τ)) ≤
      A * (a t / K * ∑ k, g k t) +
      B * (a t / K * ∑ k, g k t * expFilter (α k) (initial k) a t) := by
  have hi : IntervalIntegrable a volume 0 t := by
    apply intervalIntegrable_iff.mpr
    exact IntegrableOn.of_bound measure_Ioc_lt_top haM.aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (ha x).1] using (ha x).2)
  let w (x : ℝ) := a t / K * ∑ k, g k t * impulse (α k) x t
  have hw : Continuous w := by unfold w impulse; fun_prop
  have splitIntegral : (∫ x in (0:ℝ)..t, feedbackKernel a g α t x * (A+B*a x)) =
      A * (∫ x in (0:ℝ)..t, feedbackKernel a g α t x) +
      B * (∫ x in (0:ℝ)..t, feedbackKernel a g α t x * a x) := by
    have he (q : ℝ → ℝ) : (∫ x in (0:ℝ)..t, feedbackKernel a g α t x * q x) =
        ∫ x in (0:ℝ)..t, w x * q x :=
      intervalIntegral.integral_congr_Ioo_of_le ht fun x hx => by
        simp only [feedbackKernel, if_pos hx.2, w]
    have he1 := he (fun _ => 1)
    simp only [mul_one] at he1
    rw [he, he1, he a, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hw.intervalIntegrable 0 t).const_mul A)
        ((hi.continuousOn_mul hw.continuousOn).const_mul B)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have bounds := kernel_source_time_bounds α initial hb ht (ha t).1 hg hi
  rw [splitIntegral]
  exact add_le_add (mul_le_mul_of_nonneg_left bounds.1 hA) (mul_le_mul_of_nonneg_left bounds.2 hB)

end Feedback
