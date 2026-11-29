import Feedback.RawVolterra
import Feedback.RawRegular

/-! Linearity and integrability for tests of a fixed column, followed by
selection of that column at the actual observation time. -/
noncomputable section
open MeasureTheory Set
namespace Feedback

theorem WindowBound.select {n : ℕ} {S : ℝ} (pick : ℝ → Fin n) (hp : Measurable pick)
    (f : Fin n → ℝ → ℝ) (hf : ∀ j, WindowBound S (f j)) :
    WindowBound S (fun t => f (pick t) t) := by
  have hm : Measurable (fun p : ℝ × Fin n => f p.2 p.1) :=
    measurable_from_prod_countable_left fun j => (hf j).measurable
  choose C hC hb using fun j => (hf j).bounded
  refine ⟨hm.comp (measurable_id.prodMk hp),
    ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j,fun t ht => ?_⟩⟩
  exact (hb (pick t) t ht).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ (pick t)))

theorem WindowBound.interval {S : ℝ} {f : ℝ → ℝ} (hf : WindowBound S f) (hS : 0 ≤ S) :
    IntervalIntegrable f volume 0 S :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr (hf.regular ⟨hS,le_rfl⟩)

namespace MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def sourceProjection (g : Fin c.K → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, runKernel c z g t τ * f τ

theorem sourceProjection_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hgM : ∀ k, Measurable (g k)) (hg : ∀ k t, g k t ∈ Icc 0 3)
    {f : ℝ → ℝ} (hf : WindowBound c.S f) : WindowBound c.S (sourceProjection c z g f) := by
  let W := runKernel c z g
  let F (t u : ℝ) := if 0 < u ∧ u ≤ t then W t u * f u else 0
  have hm : Measurable (Function.uncurry F) :=
    ((runKernel_measurable c z g hgM).mul (hf.measurable.comp measurable_snd)).ite
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))
      measurable_const
  have eq (t : ℝ) : (∫ u, F t u) = sourceProjection c z g f t := by
    simpa only [F,Set.indicator_apply,Set.mem_Ioc,sourceProjection,W] using
      (integral_indicator (μ := volume) (s := Ioc 0 t) (f := fun u => W t u * f u) measurableSet_Ioc)
  obtain ⟨C,hC,hb⟩ := hf.bounded
  have hme : Measurable (fun t => ∫ u : ℝ, F t u) :=
    (hm.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  refine ⟨by simpa only [eq] using hme,
    ⟨12*C*c.S,by positivity [c.S_pos],fun t ht => ?_⟩⟩
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 t)
    (f := fun u => W t u*f u) measure_Ioc_lt_top (C := 12*C) (by
      intro u hu
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (runKernel_abs_le c z hs hs' g hg t u) (hb u ⟨hu.1.le,hu.2.trans ht.2⟩)
        (abs_nonneg _) (by norm_num))
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))

theorem sourceWeighted_integrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hgM : ∀ k, Measurable (g k)) (hg : ∀ k t, g k t ∈ Icc 0 3)
    {f : ℝ → ℝ} (hf : WindowBound c.S f) (t : ℝ) (ht : t ∈ Icc 0 c.S) :
    IntegrableOn (fun u => runKernel c z g t u * f u) (Ioc 0 t) := by
  obtain ⟨C,_,hb⟩ := hf.bounded
  have hm : Measurable (fun u => runKernel c z g t u * f u) :=
    ((runKernel_measurable c z g hgM).comp
      (show Measurable (fun u : ℝ => (t,u)) from measurable_const.prodMk measurable_id)).mul hf.measurable
  apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable (12*C)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with u hu
  change |runKernel c z g t u * f u| ≤ 12*C
  rw [abs_mul]
  exact mul_le_mul (runKernel_abs_le c z hs hs' g hg t u) (hb u ⟨hu.1.le,hu.2.trans ht.2⟩)
    (abs_nonneg _) (by norm_num)

end MatrixRun
end Feedback
