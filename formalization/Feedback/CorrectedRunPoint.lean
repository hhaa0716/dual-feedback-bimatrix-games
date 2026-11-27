import Feedback.CorrectedRunValue
import Feedback.PotentialProfilePoint
import Feedback.PotentialScaleIdentities

/-! The signed terms in the continuum profile agree with the six finite
corrections whose normalized time integral has been bounded. -/
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Feedback.MatrixRun

variable {m n : ℕ} {value : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h (39703/200000) value)

theorem paper_six_eq_profile (t : ℝ) :
    let c := ScaleIntegrals.stepProfile (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
    let Z := paperBranch .long run (paperBuffer .long) t
    paperSixCorrections .long run t = PotentialProfilePoint.profileCorrection c Z := by
  intro c Z
  have ht : paperBaselineTail .long run t =
      ∫ x in (2/3:ℝ)..1, paperTailDensity x*(BaselineLambda.ψ (c x)*(Z-c x)) := by
    have h := ScaleIntegrals.tail_test_integral Clock.long
      (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
      (fun y => BaselineLambda.ψ y*(Z-y))
    change (∫ x in (2/3:ℝ)..1, paperTailDensity x*(BaselineLambda.ψ (c x)*(Z-c x))) = _ at h
    rw [h,paperBaselineTail]
    ring
  have hu : paperHeadMean .long run t = HeadEnvelope.headMean c := paperHeadMean_integral .long run t
  have hv : paperFullTail .long run t = TailCoordinates.mass c := paperFullTail_integral .long run t
  unfold paperSixCorrections PotentialProfilePoint.profileCorrection
  simp only [Pi.add_apply,Pi.sub_apply,paperHeadCorrection,paperTailPotential]
  rw [paperBaselineHeadOne_integral,paperBaselineHeadTwo_integral,paperTailCorrection_integral,
    ht,hu,hv]

variable [Nonempty (Fin n)] (second : ReferenceOutputs .long run)

theorem paper_corrected_point {t : ℝ} (ht : 0 ≤ t) :
    let c := ScaleIntegrals.stepProfile (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
    let Z := paperBranch .long run (paperBuffer .long) t
    correctedRunValue run second t ≤ Pointwise.profileValue c Z (physicalWeight .long run second t) := by
  intro c Z
  have h := paper_physical_le_profile run second ht
  dsimp only at h
  rw [← paper_six_eq_profile run t] at h
  exact sub_le_iff_le_add.mpr h

theorem paper_corrected_cube {t : ℝ} (ht : 0 ≤ t) :
    let c := ScaleIntegrals.stepProfile (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
    let Z := paperBranch .long run (paperBuffer .long) t
    correctedRunValue run second t ≤ Cube.finalObjective Z (HeadEnvelope.headMean c) (TailCoordinates.mass c) := by
  intro c Z
  have hη := dualWeight_bounds (1/5) (second (TimeSupport.cell .long t)).π (by norm_num : (1/5:ℝ) ≤ 1/2)
  have hw : physicalWeight .long run second t ∈ Icc (1/5:ℝ) (4/5) :=
    ⟨hη.1,by change dualWeight _ _ ≤ _; linarith only [hη.2]⟩
  exact (paper_corrected_point run second ht).trans (paper_pointwise run ht hw)

end Feedback.MatrixRun
