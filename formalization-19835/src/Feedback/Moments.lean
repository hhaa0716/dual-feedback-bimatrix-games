import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The temporal moment identities in Section 4 and Appendix C.3. The ODE is stated
almost everywhere, so finitely many jumps in the forcing do not affect the result.
The independent variable in these identities is time, not the scale index. -/

open MeasureTheory Set
open scoped BigOperators Interval

namespace Feedback

/-- A scalar filter law. The forcing can be discontinuous at the algorithm's grid points. -/
def AEFollows (a A : ℝ → ℝ) (α l r : ℝ) : Prop :=
  ∀ᵐ t : ℝ, t ∈ uIcc l r → deriv A t = α * (a t - A t)

/-- Integrating-factor expression for a continuous-time exponential filter started
at time zero from b. -/
noncomputable def expFilter (α b : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-α * t) * (b + ∫ v in (0:ℝ)..t, (α * Real.exp (α * v)) * a v)

/-- The moment identities apply to the actual exponential filter for any
interval-integrable forcing, including the paper's finite cell extension. -/
theorem expFilter_regular {a : ℝ → ℝ} {S α b : ℝ}
    (ha : IntervalIntegrable a volume 0 S) :
    AbsolutelyContinuousOnInterval (expFilter α b a) 0 S ∧
      AEFollows a (expFilter α b a) α 0 S := by
  let h := fun v : ℝ => (α * Real.exp (α * v)) * a v
  have hc : ContinuousOn (fun v : ℝ => α * Real.exp (α * v)) (uIcc 0 S) := by fun_prop
  have hi : IntervalIntegrable h volume 0 S := ha.continuousOn_mul hc
  have hj := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hexp : ContDiffOn ℝ 1 (fun t : ℝ => Real.exp (-α * t)) (uIcc 0 S) := by fun_prop
  have hconst : ContDiffOn ℝ 1 (fun _ : ℝ => b) (uIcc 0 S) := by fun_prop
  constructor
  · exact hexp.absolutelyContinuousOnInterval.fun_mul
      (hconst.absolutelyContinuousOnInterval.add hj)
  · unfold AEFollows
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hm
    have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have hj' := (ht hm 0 left_mem_uIcc).const_add b
    have hF := hlin.exp.mul hj'
    change deriv ((fun x : ℝ => Real.exp (-α * x)) * (fun x => b + ∫ v in (0:ℝ)..x, h v)) t = _
    rw [hF.deriv]
    have he : Real.exp (-(α * t)) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [expFilter, h, neg_mul] at *
    linear_combination α * a t * he

/-- Weighted defect of the first filter moment, including the change in weight. -/
theorem first_filter_moment {a A g : ℝ → ℝ} {α l r : ℝ}
    (hA : AbsolutelyContinuousOnInterval A l r)
    (hg : AbsolutelyContinuousOnInterval g l r) (hode : AEFollows a A α l r) :
    α * (∫ t in l..r, g t * (a t - A t)) =
      g r * A r - g l * A l - ∫ t in l..r, deriv g t * A t := by
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ t in l..r, g t * deriv A t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hode] with t ht hmem
      rw [ht (uIoc_subset_uIcc hmem)]
      ring
    _ = _ := hg.integral_mul_deriv_eq_deriv_mul hA

/-- Weighted defect of the second filter moment. The factor of two comes from
differentiating the squared filtered input. -/
theorem second_filter_moment {a A g : ℝ → ℝ} {α l r : ℝ}
    (hA : AbsolutelyContinuousOnInterval A l r)
    (hg : AbsolutelyContinuousOnInterval g l r) (hode : AEFollows a A α l r) :
    (2 * α) * (∫ t in l..r, g t * (a t * A t - A t ^ 2)) =
      g r * A r ^ 2 - g l * A l ^ 2 - ∫ t in l..r, deriv g t * A t ^ 2 := by
  have hs : AbsolutelyContinuousOnInterval (fun t => A t ^ 2) l r := by
    simpa only [pow_two] using hA.fun_mul hA
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ t in l..r, g t * deriv (fun x => A x ^ 2) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hode, hA.ae_differentiableAt] with t ht hdiff hmem
      have h := uIoc_subset_uIcc hmem
      have hd := (hdiff h).hasDerivAt.mul (hdiff h).hasDerivAt
      rw [show (fun x => A x ^ 2) = A * A by funext x; simp only [Pi.mul_apply, pow_two],
        hd.deriv, ht h]
      ring
    _ = _ := hg.integral_mul_deriv_eq_deriv_mul hs

private theorem weighted_derivative_bound {g A : ℝ → ℝ} {S D B : ℝ}
    (hS : 0 ≤ S) (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → |deriv g t| ≤ D)
    (hA : ∀ t ∈ uIcc 0 S, |A t| ≤ B) :
    |∫ t in (0:ℝ)..S, deriv g t * A t| ≤ D * B * S := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (0:ℝ)) (b := S) (f := fun t => deriv g t * A t) (C := D * B) (by
      filter_upwards [hD] with t ht hmem
      have hm := uIoc_subset_uIcc hmem
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (ht hm) (hA t hm) (abs_nonneg _) ((abs_nonneg _).trans (ht hm)))
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hS] using h

/-- The endpoint and moving-weight errors for both moments, as averages over time.
For the fast gates use D ≤ 3 α_buffer; for constant tail weights use D = 0. -/
theorem filter_moment_error_bounds {a A g : ℝ → ℝ} {α S D : ℝ}
    (hα : 0 < α) (hS : 0 < S) (hA : AbsolutelyContinuousOnInterval A 0 S)
    (hg : AbsolutelyContinuousOnInterval g 0 S) (hode : AEFollows a A α 0 S)
    (hrange : ∀ t ∈ uIcc 0 S, 0 ≤ A t ∧ A t ≤ 4)
    (hgate : ∀ t ∈ uIcc 0 S, 0 ≤ g t ∧ g t ≤ 3)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → |deriv g t| ≤ D) :
    (∫ t in (0:ℝ)..S, g t * (a t - A t)) / S ≤ (12 + 4 * D * S) / (S * α) ∧
    (∫ t in (0:ℝ)..S, g t * (a t * A t - A t ^ 2)) / S ≤
      (24 + 8 * D * S) / (S * α) := by
  have h0 := hrange 0 left_mem_uIcc
  have h1 := hrange S right_mem_uIcc
  have g0 := hgate 0 left_mem_uIcc
  have g1 := hgate S right_mem_uIcc
  have h1end : g S * A S ≤ 12 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr g1.2) h1.1]
  have hsquare (t : ℝ) (ht : t ∈ uIcc 0 S) : A t ^ 2 ≤ 16 := by
    obtain ⟨hm,hM⟩ := hrange t ht
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ 4 + A t by linarith)]
  have h2end : g S * A S ^ 2 ≤ 48 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr g1.2) (sq_nonneg (A S)), hsquare S right_mem_uIcc]
  have b1 := weighted_derivative_bound hS.le hD (A := A) (B := 4) (by
    intro t ht
    simpa [abs_of_nonneg (hrange t ht).1] using (hrange t ht).2)
  have b2 := weighted_derivative_bound hS.le hD (A := fun t => A t ^ 2) (B := 16) (by
    intro t ht
    simpa [abs_of_nonneg (sq_nonneg (A t))] using hsquare t ht)
  have i1 := first_filter_moment hA hg hode
  have i2 := second_filter_moment hA hg hode
  constructor
  · apply (div_le_div_iff₀ hS (mul_pos hS hα)).mpr
    have h : (∫ t in (0:ℝ)..S, g t * (a t - A t)) * α ≤ 12 + 4 * D * S := by
      nlinarith [(abs_le.mp b1).1, mul_nonneg g0.1 h0.1]
    nlinarith [mul_le_mul_of_nonneg_right h hS.le]
  · apply (div_le_div_iff₀ hS (mul_pos hS hα)).mpr
    have h : (∫ t in (0:ℝ)..S, g t * (a t * A t - A t ^ 2)) * α ≤ 24 + 8 * D * S := by
      nlinarith [(abs_le.mp b2).1, mul_nonneg g0.1 (sq_nonneg (A 0))]
    nlinarith [mul_le_mul_of_nonneg_right h hS.le]

/-- Exact weighted second-moment decomposition on any finite set of scales.
The centering hypothesis does not require dividing by the total weight. -/
theorem weighted_second_moment {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (m : ℝ)
    (hm : ∑ i ∈ s, w i * x i = (∑ i ∈ s, w i) * m) :
    ∑ i ∈ s, w i * x i ^ 2 =
      (∑ i ∈ s, w i) * m ^ 2 + ∑ i ∈ s, w i * (x i - m) ^ 2 := by
  have he : ∑ i ∈ s, w i * (x i - m)^2 =
      ∑ i ∈ s, ((w i * x i^2 - (w i * x i) * (2*m)) + w i * m^2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hm]
  ring

end Feedback
