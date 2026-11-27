import Feedback.RawFubini
import Feedback.Failure

/-! Compact-time bounded integrands for the two-time Volterra reduction. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback

/-- A jointly measurable integrand which is bounded on the time triangle
has an integrable source marginal over the complete observation window. -/
theorem triangle_marginal_integrable {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C)
    (F : ℝ → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    (hbound : ∀ t ∈ Ioc 0 S, ∀ u ∈ Ioc 0 t, |F t u| ≤ C) :
    IntervalIntegrable (fun t => ∫ u in Ioc 0 t, F t u) volume 0 S := by
  let D := Ioc (0:ℝ) S
  let W (t u : ℝ) := if u ≤ t then F t u else 0
  have hm : Measurable (Function.uncurry W) :=
    hF.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
  have hrect : ∀ᵐ p ∂((volume.restrict D).prod (volume.restrict D)), p ∈ D ×ˢ D := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hint : Integrable (Function.uncurry W) ((volume.restrict D).prod (volume.restrict D)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable C
    filter_upwards [hrect] with p hp
    dsimp only [Function.uncurry,W]
    split_ifs with h
    · exact hbound p.1 hp.1 p.2 ⟨hp.2.1,h⟩
    · simpa using hC
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2
  apply hint.integral_prod_left.congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioc] with t ht
  change (∫ u in Ioc 0 S, (Iic t).indicator (F t) u) = _
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr ht.2]

/-- Mean inequalities can use a pointwise majorant even when the upper
integrand is assembled from multiple independent terms. -/
theorem mean_on_window_mono {S : ℝ} (hS : 0 ≤ S) {f g : ℝ → ℝ}
    (hfi : IntervalIntegrable f volume 0 S) (hgi : IntervalIntegrable g volume 0 S)
    (hb : ∀ t ∈ Icc 0 S, f t ≤ g t) :
    timeMean S f ≤ timeMean S g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hS hfi hgi hb) hS

end Feedback
