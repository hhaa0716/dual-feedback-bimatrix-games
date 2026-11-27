import Feedback.Failure
import Mathlib.MeasureTheory.Integral.Prod

/-! Integral of the pointwise Volterra separation on the physical time triangle.
The source and observation kernels are functions on the same square. -/
open MeasureTheory Set
namespace Feedback

private theorem raw_causal_inner {S t : ℝ} (ht : t ≤ S) (F : ℝ → ℝ)
    (hz : ∀ u, t ≤ u → F u = 0) :
    (∫ u in Ioc 0 S, F u) = ∫ u in Ioc 0 t, F u := by
  calc
    _ = ∫ u in Ioc 0 S, (Ioc 0 t).indicator F u := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      by_cases h : u ≤ t
      · exact (indicator_of_mem (show u ∈ Ioc 0 t from ⟨hu.1,h⟩) _).symm
      · rw [indicator_of_notMem (fun H => h H.2) _, hz u (by linarith)]
    _ = _ := by rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right ht)]

private theorem raw_square_mean {S : ℝ} (hS : 0 < S) (F : ℝ × ℝ → ℝ)
    (hi : Integrable F ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 S))))
    (hz : ∀ t u, t ≤ u → F (t,u) = 0) :
    (∫ p, F p ∂((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 S)))) / S =
    timeMean S (fun t => ∫ u in Ioc 0 t, F (t,u)) := by
  rw [timeMean, intervalIntegral.integral_of_le hS.le, integral_prod F hi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun t ht => raw_causal_inner ht.2 _ (hz t)

/-- Integrating a pointwise separation on the open time triangle splits its
affine losses into the mass and the slope mass. A source strictly before U
contributes the kernel mass up to U, including either convention at U. -/
theorem raw_kernel_mean_separated {S U A B d μ CW CX Ca : ℝ}
    (W x : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (hS : 0 < S) (_hU : 0 ≤ U) (hUS : U ≤ S)
    (hW : Measurable (Function.uncurry W)) (hx : Measurable (Function.uncurry x))
    (ha : Measurable a)
    (hbW : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc 0 S, |W t u| ≤ CW)
    (hbx : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc 0 S, |x t u| ≤ CX)
    (hba : ∀ u ∈ Icc 0 S, |a u| ≤ Ca)
    (hn : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc 0 S, 0 ≤ W t u)
    (hcausal : ∀ t u, t ≤ u → W t u = 0)
    (hsep : ∀ t ∈ Icc 0 S, ∀ u ∈ Icc 0 t,
      0 ≤ x t u + A + B*a u + (if u<U then d else 0) + μ) :
    0 ≤ timeMean S (fun t => ∫ u in Ioc 0 t, W t u*x t u) +
      A*timeMean S (fun t => ∫ u in Ioc 0 t, W t u) +
      B*timeMean S (fun t => ∫ u in Ioc 0 t, W t u*a u) +
      timeMean S (fun t => d * ∫ u in Ioc 0 U, W t u) +
      μ*timeMean S (fun t => ∫ u in Ioc 0 t, W t u) := by
  let D := Ioc (0:ℝ) S
  let ν := (volume.restrict D).prod (volume.restrict D)
  have hm : ∀ᵐ p ∂ν, p ∈ D ×ˢ D := by
    dsimp [ν, D]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  let F : ℝ × ℝ → ℝ := fun p => W p.1 p.2
  let X : ℝ × ℝ → ℝ := fun p => W p.1 p.2 * x p.1 p.2
  let Y : ℝ × ℝ → ℝ := fun p => W p.1 p.2 * a p.2
  let J : ℝ × ℝ → ℝ := fun p => if p.2 ∈ Ioo 0 U then W p.1 p.2 else 0
  have h0W : 0 ≤ CW := (abs_nonneg (W 0 0)).trans
    (hbW 0 ⟨le_rfl, hS.le⟩ 0 ⟨le_rfl, hS.le⟩)
  have hFi : Integrable F ν := by
    apply Integrable.of_bound hW.aestronglyMeasurable CW
    filter_upwards [hm] with p hp
    exact hbW p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)
  have hXi : Integrable X ν := by
    apply Integrable.of_bound (hW.mul hx).aestronglyMeasurable (CW*CX)
    filter_upwards [hm] with p hp
    have ht := Ioc_subset_Icc_self hp.1
    have hu := Ioc_subset_Icc_self hp.2
    change |W p.1 p.2 * x p.1 p.2| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hbW _ ht _ hu) (hbx _ ht _ hu) (abs_nonneg _) h0W
  have hYi : Integrable Y ν := by
    apply Integrable.of_bound (hW.mul (ha.comp measurable_snd)).aestronglyMeasurable (CW*Ca)
    filter_upwards [hm] with p hp
    have ht := Ioc_subset_Icc_self hp.1
    have hu := Ioc_subset_Icc_self hp.2
    change |W p.1 p.2 * a p.2| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hbW _ ht _ hu) (hba _ hu) (abs_nonneg _) h0W
  have hJi : Integrable J ν := by
    apply Integrable.of_bound (Measurable.ite (measurable_snd measurableSet_Ioo)
      hW measurable_const).aestronglyMeasurable CW
    filter_upwards [hm] with p hp
    change |if p.2 ∈ Ioo 0 U then W p.1 p.2 else 0| ≤ CW
    split_ifs
    · exact hbW p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)
    · simpa only [abs_zero] using h0W
  have hpos : 0 ≤ ∫ p, (X p + A*F p + B*Y p + d*J p + μ*F p) ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [hm] with p hp
    change (0:ℝ) ≤ X p + A*F p + B*Y p + d*J p + μ*F p
    have ht := Ioc_subset_Icc_self hp.1
    have hu := Ioc_subset_Icc_self hp.2
    by_cases h : p.2 ≤ p.1
    · have hh := mul_nonneg (hn _ ht _ hu) (hsep _ ht _ ⟨hu.1, h⟩)
      dsimp only [X,F,Y,J]
      by_cases huU : p.2 < U
      · rw [if_pos ⟨hp.2.1, huU⟩]
        rw [if_pos huU] at hh
        linarith only [hh]
      · rw [if_neg (fun h' => huU h'.2)]
        rw [if_neg huU] at hh
        linarith only [hh]
    · simp [X,F,Y,J,hcausal _ _ (le_of_not_ge h)]
  have i1 : Integrable (fun p => X p + A*F p) ν := hXi.add (hFi.const_mul A)
  have i2 : Integrable (fun p => X p + A*F p + B*Y p) ν := i1.add (hYi.const_mul B)
  have i3 : Integrable (fun p => X p + A*F p + B*Y p + d*J p) ν := i2.add (hJi.const_mul d)
  rw [integral_add i3 (hFi.const_mul μ),
      integral_add i2 (hJi.const_mul d), integral_add i1 (hYi.const_mul B),
      integral_add hXi (hFi.const_mul A)] at hpos
  simp only [integral_const_mul] at hpos
  have heX := raw_square_mean hS X hXi (fun t u h => by simp [X, hcausal t u h])
  have heF := raw_square_mean hS F hFi hcausal
  have heY := raw_square_mean hS Y hYi (fun t u h => by simp [Y, hcausal t u h])
  have heJ : d * (∫ p, J p ∂ν) / S =
      timeMean S (fun t => d * ∫ u in Ioc 0 U, W t u) := by
    unfold timeMean
    rw [intervalIntegral.integral_of_le hS.le, integral_const_mul, integral_prod J hJi]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    have hcut : (∫ u in Ioc 0 S, (Ioo 0 U).indicator (W t) u) = ∫ u in Ioc 0 U, W t u := by
      rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hUS)),
      setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    simpa only [Set.indicator_apply, J, D] using hcut
  change 0 ≤ timeMean S (fun t => ∫ u in Ioc 0 t, X (t,u)) +
    A*timeMean S (fun t => ∫ u in Ioc 0 t, F (t,u)) +
    B*timeMean S (fun t => ∫ u in Ioc 0 t, Y (t,u)) +
    timeMean S (fun t => d * ∫ u in Ioc 0 U, W t u) +
    μ*timeMean S (fun t => ∫ u in Ioc 0 t, F (t,u))
  rw [← heX, ← heF, ← heY, ← heJ]
  simpa only [add_div, mul_div_assoc] using (div_nonneg hpos hS.le)

end Feedback

