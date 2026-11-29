import Feedback.RawFubini

/-! Reorder the scale-averaged column-kernel error on the physical time
triangle. The multiplier may jump between the discrete time cells. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.ColumnDecoupling

private def weighted {K : ℕ} (a : ℝ → ℝ) (H : Fin K → ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  (∑ r, a p.1 * H r p)/(K:ℝ)

private theorem bounded_weight {K : ℕ} (S : ℝ) (a : ℝ → ℝ)
    (ha : Measurable a) (hb : ∀ t, |a t| ≤ 4)
    (H : Fin K → ℝ × ℝ → ℝ) (hH : ∀ r, Continuous (H r)) :
    Measurable (weighted a H) ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ (Icc 0 S ×ˢ Icc 0 S), |weighted a H p| ≤ C := by
  let P (p : ℝ × ℝ) := (∑ r, H r p)/(K:ℝ)
  have hp : Continuous P := (continuous_finsetSum _ (fun r _ => hH r)).div_const _
  have heq (p : ℝ × ℝ) : weighted a H p = a p.1 * P p := by
    rw [weighted, ← Finset.mul_sum]
    dsimp only [P]
    ring
  have hmeas : weighted a H = fun p => a p.1 * P p := funext heq
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (K := Icc 0 S ×ˢ Icc 0 S) (f := fun p => |P p|) hp.abs.continuousOn
  refine ⟨hmeas ▸ (ha.comp measurable_fst).mul hp.measurable,
    4 * max 0 M, by positivity, ?_⟩
  intro p h
  rw [heq, abs_mul]
  exact mul_le_mul (hb _) ((hM (mem_image_of_mem _ h)).trans (le_max_right _ _))
    (abs_nonneg _) (by norm_num)

/-- Integrability in observation time of the inner, causal integral. -/
theorem outer_intervalIntegrable {K : ℕ} {S : ℝ} (hS : 0 ≤ S) (a : ℝ → ℝ)
    (ha : Measurable a) (hb : ∀ t, |a t| ≤ 4) (H : Fin K → ℝ × ℝ → ℝ)
    (hH : ∀ r, Continuous (H r)) :
    IntervalIntegrable (fun t => ∫ v in (0:ℝ)..t, (∑ r, a t*H r (t,v))/(K:ℝ))
      volume 0 S := by
  obtain ⟨hm,C,hC,hbnd⟩ := bounded_weight S a ha hb H hH
  let D := Ioc (0:ℝ) S
  let W (p : ℝ × ℝ) := if p.2 ≤ p.1 then weighted a H p else 0
  have hW : Measurable W := hm.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
  have hi : Integrable W ((volume.restrict D).prod (volume.restrict D)) := by
    apply Integrable.of_bound hW.aestronglyMeasurable C
    have hrect : ∀ᵐ p ∂((volume.restrict D).prod (volume.restrict D)), p ∈ D ×ˢ D := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hrect] with p hp
    dsimp only [W]
    split_ifs
    · exact hbnd p ⟨Ioc_subset_Icc_self hp.1,Ioc_subset_Icc_self hp.2⟩
    · simpa only [norm_zero] using hC
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr
  apply hi.integral_prod_left.congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 S) measurableSet_Ioc] with t ht
  change (∫ v in Ioc 0 S, (Iic t).indicator (fun v => weighted a H (t,v)) v) =
    ∫ v in (0:ℝ)..t, weighted a H (t,v)
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr ht.2,
    intervalIntegral.integral_of_le ht.1.le]

/-- Fubini on the causal triangle followed by the finite sum over scales.
The two normalizations are exactly those of the time-averaged error. -/
theorem triangle_mean_swap {K : ℕ} {S : ℝ} (hS : 0 ≤ S) (a : ℝ → ℝ)
    (ha : Measurable a) (hb : ∀ t, |a t| ≤ 4) (H : Fin K → ℝ × ℝ → ℝ)
    (hH : ∀ r, Continuous (H r)) :
    (∫ t in (0:ℝ)..S, ∫ v in (0:ℝ)..t, (∑ r, a t*H r (t,v))/(K:ℝ))/S =
      (∫ v in (0:ℝ)..S, (∑ r, ∫ t in v..S, a t*H r (t,v))/(K:ℝ))/S := by
  obtain ⟨hm,C,hC,hbnd⟩ := bounded_weight S a ha hb H hH
  have hint (r : Fin K) (v : ℝ) : IntervalIntegrable (fun t => a t * H r (t,v)) volume v S := by
    have hai : IntervalIntegrable a volume v S := intervalIntegrable_iff.mpr
      (IntegrableOn.of_bound measure_Ioc_lt_top ha.aestronglyMeasurable 4
        (Filter.Eventually.of_forall fun t => hb t))
    exact hai.mul_continuousOn ((hH r).comp (continuous_id.prodMk continuous_const)).continuousOn
  congr 1
  rw [intervalIntegral.integral_of_le hS, intervalIntegral.integral_of_le hS]
  calc
    _ = ∫ t in Ioc 0 S, ∫ v in Ioc 0 t, weighted a H (t,v) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact intervalIntegral.integral_of_le (f := fun v => weighted a H (t,v)) ht.1.le
    _ = ∫ v in Ioc 0 S, ∫ t in Ioc v S, weighted a H (t,v) :=
      causal_triangle_swap hC (fun t v => weighted a H (t,v)) hm
        (fun t ht v hv => hbnd (t,v) ⟨Ioc_subset_Icc_self ht, ⟨hv.1.le,hv.2.trans ht.2⟩⟩)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      dsimp only [weighted]
      rw [← intervalIntegral.integral_of_le hv.2, intervalIntegral.integral_div,
        intervalIntegral.integral_finsetSum (fun r _ => hint r v)]

end Feedback.ColumnDecoupling
