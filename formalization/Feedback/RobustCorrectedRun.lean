import Feedback.RobustCorrectedMean
import Feedback.RobustContinuum

/-! The inner run has its own signal, states and separating weight. Evaluate
the target cube on that profile after accounting for coefficient drift. -/
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Feedback.MatrixRun
open SlackParameters

variable {m n : ℕ} {value : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h inner value)

private theorem inner_corrections (t : ℝ) :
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
  rw [paperBaselineHeadOne_integral,paperBaselineHeadTwo_integral,paperTailCorrection_integral,ht,hu,hv]

variable [Nonempty (Fin n)] (second : ReferenceOutputs .long run)

theorem robust_corrected_point {t : ℝ} (ht : 0 ≤ t) :
    let c := ScaleIntegrals.stepProfile (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
    let Z := paperBranch .long run (paperBuffer .long) t
    robustCorrectedRunValue run second t ≤
      Pointwise.profileValue c Z (physicalWeight .long run second t) + 2/10^10 := by
  intro c Z
  have h := robust_physical_le_profile run second ht
  dsimp only at h
  rw [← inner_corrections run t] at h
  apply sub_le_iff_le_add.mpr
  exact h.trans_eq (by ring)

theorem robust_corrected_cube {t : ℝ} (ht : 0 ≤ t) :
    let c := ScaleIntegrals.stepProfile (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
    let Z := paperBranch .long run (paperBuffer .long) t
    robustCorrectedRunValue run second t ≤ Cube.finalObjective Z (HeadEnvelope.headMean c) (TailCoordinates.mass c) +
      2/10^10 := by
  intro c Z
  have hη := dualWeight_bounds (1/5) (second (TimeSupport.cell .long t)).π (by norm_num : (1/5:ℝ) ≤ 1/2)
  have hw : physicalWeight .long run second t ∈ Icc (1/5:ℝ) (4/5) :=
    ⟨hη.1, by change dualWeight _ _ ≤ _; linarith only [hη.2]⟩
  have hs : SlackParameters.inner ≤ (1/5:ℝ) := thresholds.2.1.le.trans (by norm_num [target])
  obtain ⟨hc,hr⟩ := TailCoordinates.stepProfile_range Clock.long.K_pos
    (fun i : Fin Clock.long.K => paperBranch_range .long run thresholds.1 hs i.val ht)
  have hz := paperBranch_range .long run thresholds.1 hs (paperBuffer .long) ht
  exact (robust_corrected_point run second ht).trans
    (add_le_add (Pointwise.profile_le hc hr hz hw) (le_refl _))

end Feedback.MatrixRun
