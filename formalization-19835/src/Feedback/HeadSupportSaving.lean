import Feedback.HeadPanels

/-! Reassemble the exact reference support and signed gain on the original
head, before any panel estimate or cube bound. -/
noncomputable section
namespace Feedback.Head
open MeasureTheory Set

theorem scaled_reference_decomposition {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 (2/3)) (f u v η b κ : ℝ) :
    let A := headA f
    let T := headT c f u v
    (∫ x in (0:ℝ)..(2/3), c x*(κ*Support.value η b (A x) (T x))) =
      (∫ x in (0:ℝ)..(2/3), c x*Support.reference (A x) (T x)) -
      (∫ x in (0:ℝ)..(2/3), c x*(Support.reference (A x) (T x) -
        κ*Support.value η b (A x) (T x))) := by
  intro A T
  have ha : ContinuousOn A (uIcc 0 (2/3)) :=
    continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have ht : ContinuousOn T (uIcc 0 (2/3)) := continuousOn_const.sub
    (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc))
  have hv : ContinuousOn (fun x => κ*Support.value η b (A x) (T x)) (uIcc 0 (2/3)) := by
    unfold Support.value; fun_prop
  have hr : ContinuousOn (fun x => Support.reference (A x) (T x)) (uIcc 0 (2/3)) := by
    unfold Support.reference; fun_prop
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (hc.mul_continuousOn hr) (hc.mul_continuousOn hv)]
  ring

end Feedback.Head

