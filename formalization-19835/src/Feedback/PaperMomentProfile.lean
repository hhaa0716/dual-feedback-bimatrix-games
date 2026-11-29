import Feedback.PaperMomentCells
import Feedback.PotentialAverages
import Feedback.PotentialScaleIdentities

/-! The finite time moments agree with the head and tail terms of the
three-variable profile on every time slice. -/
open MeasureTheory Set
open scoped Interval BigOperators

namespace Feedback.MatrixRun
noncomputable section
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem paperFirstMoment_profile (t : ℝ) :
    paperFirstMoment c z t =
      (paperGateFactor (paperBranch c z (paperBuffer c) t) * paperHeadMean c z t +
        paperFullTail c z t)/2 := by
  let H := 2*c.K/3
  have hH : 3*H = 2*c.K := by cases c <;> decide
  have hr : 3*(H:ℝ) = 2*(c.K:ℝ) := by exact_mod_cast hH
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  have hH' : (0:ℝ) < H := by linarith
  have hcoef : (3/4:ℝ)/c.K = (1/2:ℝ)/(H:ℝ) := by
    apply (div_eq_div_iff hK.ne' hH'.ne').mpr
    linarith
  unfold paperFirstMoment momentGate paperHeadMean paperFullTail
  rw [gate_test_split,sum_head_fin]
  change _ = (_ * (_ / (H:ℝ)) + _)/2
  linear_combination
    (paperGateFactor (paperBranch c z (paperBuffer c) t) *
      (∑ i : Fin H, paperBranch c z i.val t)) * hcoef

theorem paperSecondMoment_profile (t : ℝ) :
    let A := fun k : Fin c.K => paperBranch c z k.val t
    let f := paperGateFactor (paperBranch c z (paperBuffer c) t)
    paperSecondMoment c z t =
      (3/4)*f*(∫ x in (0:ℝ)..(2/3), ScaleIntegrals.stepProfile A x ^ 2) +
      ∫ x in (2/3:ℝ)..1, paperTailDensity x * ScaleIntegrals.stepProfile A x ^ 2 := by
  intro A f
  unfold paperSecondMoment momentGate
  rw [gate_test_split,sum_head_fin,
    ScaleIntegrals.head_test_integral c A (fun x => x^2),
    ScaleIntegrals.tail_test_integral c A (fun x => x^2)]

end
end Feedback.MatrixRun
