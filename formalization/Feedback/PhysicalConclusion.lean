import Feedback.AllGamesReduction
import Feedback.CorrectedRunPoint
import Feedback.FailedRunMean
import Feedback.DecouplingSigned
import Feedback.PhysicalSharedObservation
import Feedback.LongLedger
import Feedback.UniformAverage
import Feedback.Cube.Cover

/-! The actual failed finite game trajectory, both signed kernel estimates,
the two moments and the six physical corrections meet at a single bound on
the explicitly defined three-coordinate real objective. -/
noncomputable section
open MeasureTheory Set
namespace Feedback.PhysicalConclusion
open AllGamesReduction MatrixRun
set_option maxHeartbeats 3000000

def UniversalBound : Prop :=
  ∀ p : CubeCover.Point, CubeCover.InsideCube p →
    Cube.finalObjective p.z p.u p.v ≤ -1/1000000

theorem exclude_of_cube (cube : UniversalBound) : ExcludeRun := by
  intro m n _ _ value run second high failed
  let c := Clock.long
  have hs : 99/500 ≤ target := by norm_num [target]
  have hs' : target ≤ 1/5 := by norm_num [target]
  have ca : clipA target = ErrorLedger.A .long := LongLedger.coefficients.1
  have cb : clipB target = ErrorLedger.B .long := LongLedger.coefficients.2
  have ha : 0 ≤ clipA target := by rw [ca]; norm_num [ErrorLedger.A]
  have hb : 0 ≤ clipB target := by rw [cb]; norm_num [ErrorLedger.B]
  obtain ⟨pick, hp, _, hraw⟩ := failed_run_mean c run
    (Fin.pos_iff_nonempty.mpr inferInstance) hs hs' high ha hb
  rw [ca,cb] at hraw
  have hker := paper_kernel_signed_mean c run hs hs' pick hp
  have hsup := observed_shared_mean c run hs hs' second failed pick hp
  have hcorr := paper_corrected_mean run second failed
  have hi := correctedRunValue_integrable run second failed
  have sep : 0 ≤ timeMean c.S (correctedRunValue run second) +
      (LongLedger.raw c + LongLedger.kernels c + LongLedger.support c + LongLedger.potentials c) := by
    unfold LongLedger.raw LongLedger.kernels LongLedger.support LongLedger.potentials
    unfold PotentialLedger.baseline PotentialLedger.additional at hcorr
    dsimp only [c] at hraw hker hsup ⊢
    linarith only [hraw,hker,hsup,hcorr]
  have cap (t : ℝ) (ht : t ∈ Icc 0 c.S) :
      correctedRunValue run second t ≤ -1/1000000 := by
    let η := physicalWeight c run second t
    have hweight := dualWeight_bounds (1/5) (second (TimeSupport.cell c t)).π
      (by norm_num : (1/5 : ℝ) ≤ 1/2)
    have hη : η ∈ Icc (1/5:ℝ) (4/5) :=
      ⟨hweight.1,by change dualWeight _ _ ≤ _; linarith only [hweight.2]⟩
    let p := envelopeState run t
    have hbox : CubeCover.InsideCube ⟨p.1 0,p.1 1,p.1 2⟩ :=
      ⟨p.2 0,p.2 1,p.2 2⟩
    have hupper : cubeValue p ≤ -1/1000000 :=
      cube ⟨p.1 0,p.1 1,p.1 2⟩ hbox
    have hp := paper_profile_cube (η := η) run ht.1 hη
    exact (paper_corrected_point run second ht.1).trans (hp.trans hupper)
  have negative := UniformAverage.mean_cap c.S_pos hi cap
  dsimp only [c] at sep negative
  linarith only [negative,sep,LongLedger.long_margin]

/-- The remaining argument is one numerical inequality for the specific
objective, entirely independent of the input matrix and algorithm. -/
theorem game_guarantee_of_cube (cube : UniversalBound)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    PaperAlgorithm.Certified R C rationalTarget (PaperAlgorithm.paperOutput R C .long rationalTarget) :=
  all_rational_of_exclusion (exclude_of_cube cube) R C hR hC

#print axioms game_guarantee_of_cube
end Feedback.PhysicalConclusion

