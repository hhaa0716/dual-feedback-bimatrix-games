import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! A nonnegative density may jump at the physical scale boundaries.
The continuous single-crossing factor alone determines the cutoff. -/
namespace Feedback
open MeasureTheory Set

/-- The positive contribution of an antitone continuous factor is attained
on a prefix, and this prefix maximizes the signed integral over all cutoffs. -/
theorem tail_single_cross {a b : ℝ} {c s : ℝ → ℝ}
    (hab : a ≤ b) (hc : IntervalIntegrable c volume a b)
    (hc0 : ∀ t ∈ Icc a b, 0 ≤ c t)
    (hs : ContinuousOn s (Icc a b)) (hanti : AntitoneOn s (Icc a b)) :
    ∃ p ∈ Icc a b, (∫ t in a..b, c t * max (s t) 0) = (∫ t in a..p, c t * s t) ∧
      ∀ q ∈ Icc a b, (∫ t in a..q, c t * s t) ≤ ∫ t in a..p, c t * s t := by
  have hs' : ContinuousOn s (uIcc a b) := by rwa [uIcc_of_le hab]
  have hf := hc.mul_continuousOn hs'
  have hg := hc.mul_continuousOn (hs'.sup (continuousOn_const (c := (0 : ℝ))))
  have hleft {q : ℝ} (hq : q ∈ Icc a b) : uIcc a q ⊆ uIcc a b := by
    rw [uIcc_of_le hq.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hq.2
  have hright {q : ℝ} (hq : q ∈ Icc a b) : uIcc q b ⊆ uIcc a b := by
    rw [uIcc_of_le hq.2, uIcc_of_le hab]
    exact Icc_subset_Icc hq.1 le_rfl
  have hupper (q : ℝ) (hq : q ∈ Icc a b) : (∫ t in a..q, c t * s t) ≤
      ∫ t in a..b, c t * max (s t) 0 := by
    have hmono := intervalIntegral.integral_mono_on hq.1 (hf.mono_set (hleft hq))
      (hg.mono_set (hleft hq)) (fun t ht =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hc0 t ⟨ht.1, ht.2.trans hq.2⟩))
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (hleft hq)) (hg.mono_set (hright hq))
    have hnn : 0 ≤ ∫ t in q..b, c t * max (s t) 0 :=
      intervalIntegral.integral_nonneg hq.2 (fun t ht =>
        mul_nonneg (hc0 t ⟨hq.1.trans ht.1, ht.2⟩) (le_max_right _ _))
    exact hmono.trans ((le_add_of_nonneg_right hnn).trans_eq hsum)
  suffices he : ∃ p ∈ Icc a b, (∫ t in a..b, c t * max (s t) 0) =
      ∫ t in a..p, c t * s t by
    obtain ⟨p, hp, h⟩ := he
    exact ⟨p, hp, h, fun q hq => (hupper q hq).trans_eq h⟩
  by_cases ha : s a ≤ 0
  · refine ⟨a, left_mem_Icc.mpr hab, ?_⟩
    have hz : (∫ t in a..b, c t * max (s t) 0) = ∫ _ in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      simp only [max_eq_right ((hanti (left_mem_Icc.mpr hab) ht ht.1).trans ha), mul_zero]
    simp [hz]
  by_cases hb : 0 ≤ s b
  · refine ⟨b, right_mem_Icc.mpr hab, ?_⟩
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact congrArg (c t * ·) (max_eq_left (hb.trans (hanti ht (right_mem_Icc.mpr hab) ht.2)))
  obtain ⟨p, hp, hsp⟩ := intermediate_value_Icc' hab hs
    (show (0 : ℝ) ∈ Icc (s b) (s a) from ⟨(lt_of_not_ge hb).le, (lt_of_not_ge ha).le⟩)
  refine ⟨p, hp, ?_⟩
  have hpos : (∫ t in a..p, c t * max (s t) 0) = (∫ t in a..p, c t * s t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp.1] at ht
    have h := hanti (show t ∈ Icc a b from ⟨ht.1, ht.2.trans hp.2⟩) hp ht.2
    rw [hsp] at h
    exact congrArg (c t * ·) (max_eq_left h)
  have hz : (∫ t in p..b, c t * max (s t) 0) = ∫ _ in p..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp.2] at ht
    have h := hanti hp (show t ∈ Icc a b from ⟨hp.1.trans ht.1, ht.2⟩) ht.1
    rw [hsp] at h
    simp only [max_eq_right h, mul_zero]
  change (∫ t in a..b, c t * max (s t) 0) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set (hleft hp))
    (hg.mono_set (hright hp))]
  simpa only [hz, intervalIntegral.integral_zero, add_zero] using hpos

end Feedback
