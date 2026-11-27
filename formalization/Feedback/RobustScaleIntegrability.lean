import Feedback.PhysicalSupportSplit

/-! Integrability of the scale support at a fixed source time. Both pieces
have continuous support coefficients; the finite profile itself may jump. -/
namespace Feedback.RobustScaleIntegrability
open Set MeasureTheory PhysicalCoefficients

/-- Integrability holds for every choice of scalar parameters. No
feasibility restriction on the common support weight is needed here. -/
theorem support {K : ℕ} (hK : 0 < K) (A : Fin K → ℝ)
    (hA : ∀ i, A i ∈ Icc (1/4 : ℝ) 4) (f η b κ : ℝ) :
    IntervalIntegrable (ScaleIntegrals.continuumSupport A f η b κ) volume 0 1 := by
  let c := ScaleIntegrals.stepProfile A
  let u := (3/2)*(∫ x in (0:ℝ)..(2/3), c x)
  let v := TailCoordinates.mass c
  obtain ⟨_,hc,hr⟩ := PhysicalSupportSplit.step_regular hK A hA
  have hL : (0:ℝ) ≤ 2/3 := by norm_num
  have hR : (2/3:ℝ) ≤ 1 := by norm_num
  have hc0 (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ c x := by
    linarith only [(hr x hx).1]
  have hcH : IntervalIntegrable c volume 0 (2/3) := hc.mono_set (by
    rw [uIcc_of_le hL, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hR)
  have hcT : IntervalIntegrable c volume (2/3) 1 := hc.mono_set (by
    rw [uIcc_of_le hR, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hL le_rfl)
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hL
    (fun x hx => hc0 x ⟨hx.1, hx.2.trans hR⟩))
  have hm : (∫ x in (0:ℝ)..(2/3), c x) = (2/3)*u := by dsimp [u]; ring
  let U := Head.headA f
  let V := Head.headT c f u v
  have hU : ContinuousOn U (uIcc 0 (2/3)) :=
    continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have hV : ContinuousOn V (uIcc 0 (2/3)) := continuousOn_const.sub
    (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval' hcH left_mem_uIcc))
  have hh : ContinuousOn (fun x => κ*Support.value η b (U x) (V x)) (uIcc 0 (2/3)) := by
    unfold Support.value
    fun_prop
  have hS : ContinuousOn (TailCoordinates.signedGain c u) (uIcc (2/3:ℝ) 1) := by
    rw [uIcc_of_le hR]
    exact (TailCoordinates.signedGain_order hu hcT (fun x hx => hc0 x ⟨hL.trans hx.1,hx.2⟩)).1
  have ht : ContinuousOn (fun x => κ*Support.value η b 0
      ((3/4)*TailCoordinates.signedGain c u x)) (uIcc (2/3:ℝ) 1) := by
    unfold Support.value
    fun_prop
  change IntervalIntegrable (profileSupport c f η b κ) volume 0 1
  apply IntervalIntegrable.trans (b := (2/3:ℝ))
  · apply (hcH.mul_continuousOn hh).congr
    intro x hx
    exact (on_head hc hm (rfl : TailCoordinates.mass c = v)
      (by simpa only [uIcc_of_le hL] using (uIoc_subset_uIcc hx))).symm
  · apply (hcT.mul_continuousOn ht).congr
    intro x hx
    exact (on_tail hc hm (by rwa [uIoc_of_le hR] at hx)).symm

end Feedback.RobustScaleIntegrability
