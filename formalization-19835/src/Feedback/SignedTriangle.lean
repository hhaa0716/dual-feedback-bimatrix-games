import Feedback.RawWindow

/-! Integrate a signed comparison over the same observer-first triangle as
its positive part. No integrability is inferred from a one-sided bound. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.SignedTriangle

structure Regular (S : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry F)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 S, ∀ u ∈ Ioc 0 t, |F t u| ≤ C

theorem Regular.inner {S : ℝ} {F : ℝ → ℝ → ℝ} (h : Regular S F) {t : ℝ} (ht : t ∈ Icc 0 S) :
    IntervalIntegrable (F t) volume 0 t := by
  rcases eq_or_lt_of_le ht.1 with he | ht'
  · subst t; simp
  obtain ⟨C,_,hb⟩ := h.bound
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((h.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) C
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with u hu
  exact hb t ⟨ht',ht.2⟩ u hu

theorem Regular.outer {S : ℝ} {F : ℝ → ℝ → ℝ} (h : Regular S F) (hS : 0 ≤ S) :
    IntervalIntegrable (fun t => ∫ u in (0:ℝ)..t, F t u) volume 0 S := by
  obtain ⟨C,hC,hb⟩ := h.bound
  apply (triangle_marginal_integrable hS hC F h.measurable hb).congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := uIoc 0 S) measurableSet_uIoc] with t ht
  rw [uIoc_of_le hS] at ht
  exact (intervalIntegral.integral_of_le ht.1.le).symm

theorem Regular.excess {S : ℝ} {F G : ℝ → ℝ → ℝ} (hf : Regular S F) (hg : Regular S G) :
    Regular S (fun t u => max (F t u-G t u) 0) := by
  obtain ⟨A,hA,hfB⟩ := hf.bound
  obtain ⟨B,hB,hgB⟩ := hg.bound
  refine ⟨(hf.measurable.sub hg.measurable).max measurable_const, A+B,add_nonneg hA hB,?_⟩
  intro t ht u hu
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (add_nonneg hA hB)
  linarith only [(abs_le.mp (hfB t ht u hu)).2,(abs_le.mp (hgB t ht u hu)).1]

/-- The difference of the two signed double integrals is bounded by the
integral of their positive pointwise difference. -/
theorem mean_le_add_excess {S : ℝ} (hS : 0 ≤ S) {F G : ℝ → ℝ → ℝ}
    (hf : Regular S F) (hg : Regular S G) :
    timeMean S (fun t => ∫ u in (0:ℝ)..t, F t u) ≤
      timeMean S (fun t => ∫ u in (0:ℝ)..t, G t u) +
        timeMean S (fun t => ∫ u in (0:ℝ)..t, max (F t u-G t u) 0) := by
  let E := fun t u => max (F t u-G t u) 0
  have he : Regular S E := hf.excess hg
  have ho := mean_on_window_mono hS (hf.outer hS) ((hg.outer hS).add (he.outer hS))
    (fun t (ht : t ∈ Icc 0 S) => by
      change (∫ u in (0:ℝ)..t, F t u) ≤ (∫ u in (0:ℝ)..t, G t u) + ∫ u in (0:ℝ)..t, E t u
      rw [← intervalIntegral.integral_add (hg.inner ht) (he.inner ht)]
      apply intervalIntegral.integral_mono_on ht.1 (hf.inner ht) ((hg.inner ht).add (he.inner ht))
      intro u _
      change F t u ≤ G t u + max (F t u-G t u) 0
      linarith only [le_max_left (F t u-G t u) 0])
  unfold timeMean at ho ⊢
  rw [intervalIntegral.integral_add (hg.outer hS) (he.outer hS),add_div] at ho
  exact ho

end Feedback.SignedTriangle
