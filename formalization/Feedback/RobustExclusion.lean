import Feedback.RobustCorrectedRun
import Feedback.RobustMomentDrift
import Feedback.FailedRunMean
import Feedback.DecouplingSigned
import Feedback.PhysicalSharedObservation
import Feedback.LongLedger
import Feedback.UniformAverage
import Feedback.Cube.Cover

/-! Exclusion of failed inner-target trajectories from the same cube
inequality as the exact algorithm. The inner-to-outer comparison of the
profile costs two pointwise reserves. An additional reserve covers the
change of the two coefficients in the boundary term of the raw separation. -/
noncomputable section
open MeasureTheory Set
namespace Feedback.RobustExclusion
open SlackParameters MatrixRun

private theorem boundary_shift :
    (12*clipA SlackParameters.inner+24*clipB SlackParameters.inner)*(ErrorLedger.h₀ .long+ErrorLedger.h₁) ≤
      (12*ErrorLedger.A .long+24*ErrorLedger.B .long)*(ErrorLedger.h₀ .long+ErrorLedger.h₁) +
      1/10^10 := by
  have ha : clipA target = ErrorLedger.A .long := LongLedger.coefficients.1
  have hb : clipB target = ErrorLedger.B .long := LongLedger.coefficients.2
  obtain ⟨hA,hB⟩ := RobustMomentDrift.coefficient_drift
  rw [ha] at hA
  rw [hb] at hB
  let H := ErrorLedger.h₀ .long+ErrorLedger.h₁
  have hH : H ∈ Icc (0:ℝ) 1 := by norm_num [H,ErrorLedger.h₀,ErrorLedger.h₁,Clock.timeScale]
  have hd : (12*clipA SlackParameters.inner+24*clipB SlackParameters.inner) -
        (12*ErrorLedger.A .long+24*ErrorLedger.B .long) ≤ 36/2^40 := by
    linarith only [(abs_le.mp hA).2,(abs_le.mp hB).2]
  have h := mul_le_mul_of_nonneg_right hd hH.1
  have h' := mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ) ≤ 36/2^40)
  change (12*clipA SlackParameters.inner+24*clipB SlackParameters.inner)*H ≤
    (12*ErrorLedger.A .long+24*ErrorLedger.B .long)*H + 1/10^10
  linarith only [h,h']

/-- The sole external hypothesis bounds the published outer objective on
its closed cube. The excluded trajectory and its reference outputs both use
the smaller internal threshold. -/
theorem exclude_of_cube
    (cube : ∀ p : CubeCover.Point, CubeCover.InsideCube p →
      Cube.finalObjective p.z p.u p.v ≤ -1/1000000)
    (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (value : ℝ)
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h SlackParameters.inner value)
    (second : ReferenceOutputs .long run)
    (high : SlackParameters.inner < value) (failed : ReferenceFails .long run second) : False := by
  let c := Clock.long
  have hs := thresholds.1
  have hs' : SlackParameters.inner ≤ 1/5 := by norm_num [SlackParameters.inner,target]
  have bins := shared_fixed_point_cells SlackParameters.inner (Or.inr rfl)
  have ha : 0 ≤ clipA SlackParameters.inner := by linarith only [bins.2.1.1]
  have hb : 0 ≤ clipB SlackParameters.inner := by linarith only [bins.2.2.1.1]
  obtain ⟨pick,hp,_,hraw⟩ := failed_run_mean c run (Fin.pos_iff_nonempty.mpr inferInstance)
    hs hs' high ha hb
  have hker := paper_kernel_signed_mean c run hs hs' pick hp
  have hsup := observed_shared_mean c run hs hs' second failed pick hp
  have hcorr := robust_corrected_mean run second failed
  have hi := robustCorrectedRunValue_integrable run second failed
  have sep : 0 ≤ timeMean c.S (robustCorrectedRunValue run second) +
      (LongLedger.raw c + LongLedger.kernels c + LongLedger.support c + LongLedger.potentials c) +
      1/10^10 := by
    unfold LongLedger.raw LongLedger.kernels LongLedger.support LongLedger.potentials
    unfold PotentialLedger.baseline PotentialLedger.additional at hcorr
    dsimp only [c] at hraw hker hsup ⊢
    linarith only [hraw,hker,hsup,hcorr,boundary_shift]
  have cap (t : ℝ) (ht : t ∈ Icc 0 c.S) :
      robustCorrectedRunValue run second t ≤ -1/1000000 + 2/10^10 := by
    let A := fun i : Fin c.K => paperBranch c run i.val t
    let profile := ScaleIntegrals.stepProfile A
    let Z := paperBranch c run (paperBuffer c) t
    have hA (i : Fin c.K) : A i ∈ Icc (1/4:ℝ) 4 := paperBranch_range c run hs hs' i.val ht.1
    obtain ⟨hc,hr⟩ := TailCoordinates.stepProfile_range c.K_pos hA
    obtain ⟨hu,hv⟩ := TailCoordinates.physical_means_range hc hr
    have hz : Z ∈ Icc (1/4:ℝ) 4 := paperBranch_range c run hs hs' _ ht.1
    let p : CubeCover.Point := ⟨Z,HeadEnvelope.headMean profile,TailCoordinates.mass profile⟩
    have hpbox : CubeCover.InsideCube p := ⟨hz,hu,hv⟩
    exact (robust_corrected_cube run second ht.1).trans
      (add_le_add (cube p hpbox) (le_refl _))
  have negative := UniformAverage.mean_cap c.S_pos hi cap
  dsimp only [c] at sep negative
  linarith only [negative,sep,LongLedger.long_margin]

#print axioms exclude_of_cube
end Feedback.RobustExclusion
