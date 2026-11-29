import Feedback35.GameBridge
import Feedback35.RestrictedTimeMean
import Feedback.CorrectedRunPoint
import Feedback.FailedRunMean
import Feedback.DecouplingSigned
import Feedback.PhysicalSharedObservation
import Feedback.LongLedger

/-! Connect the original failed LP trajectory, all six signed corrections,
and the restricted certificate. Every time coordinate comes from the actual
input game. The time cut and the finite-error ledger are explicit. -/
noncomputable section
open MeasureTheory Set

namespace Feedback.Update35
open MatrixRun

abbrev threshold : ℝ := 3967/20000

def point {m n : ℕ} {value : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h threshold value)
    (t : ℝ) : CubeCover.Point :=
  let p := envelopeState run t
  ⟨p.1 0, p.1 1, p.1 2⟩

def objective (p : CubeCover.Point) : ℝ := Cube.finalObjective p.z p.u p.v

def RestrictedCap : Prop :=
  ∀ p, CubeCover.InsideCube p → (17:ℝ)/64 ≤ p.v → objective p ≤ -(8/10^8)

def GlobalCap : Prop :=
  ∀ p, CubeCover.InsideCube p → objective p ≤ 100

def Occupancy : Prop :=
  ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (value : ℝ)
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h threshold value)
    (second : ReferenceOutputs Clock.long run),
    threshold < value → ReferenceFails Clock.long run second →
    Update35Game.HasSecurityOpponent run → Update35Game.CommonInitial run →
    ∀ t ∈ Icc (SlowWarmup.split Clock.long) Clock.long.S, (17:ℝ)/64 ≤ (point run t).v

theorem exclude_of_restricted_cap (hglobal : GlobalCap)
    (cap : RestrictedCap) (occ : Occupancy) : Update35Game.ExcludeRunAt threshold := by
  intro m n _ _ value run second high failed saddle init
  let c := Clock.long
  have hs : 99/500 ≤ threshold := by norm_num [threshold]
  have hs' : threshold ≤ 1/5 := by norm_num [threshold]
  have ca : clipA threshold = ErrorLedger.A .long := LongLedger.coefficients.1
  have cb : clipB threshold = ErrorLedger.B .long := LongLedger.coefficients.2
  have ha : 0 ≤ clipA threshold := by rw [ca]; norm_num [ErrorLedger.A]
  have hb : 0 ≤ clipB threshold := by rw [cb]; norm_num [ErrorLedger.B]
  obtain ⟨pick, hp, _, hraw⟩ := failed_run_mean c run
    (Fin.pos_iff_nonempty.mpr inferInstance) hs hs' high ha hb
  rw [ca,cb] at hraw
  have hker := paper_kernel_signed_mean c run hs hs' pick hp
  have hsup := observed_shared_mean c run hs hs' second failed pick hp
  have hcorr := paper_corrected_mean run second failed
  have hi := correctedRunValue_integrable run second failed
  have necessary : 0 ≤ timeMean c.S (correctedRunValue run second) +
      (LongLedger.raw c + LongLedger.kernels c + LongLedger.support c + LongLedger.potentials c) := by
    unfold LongLedger.raw LongLedger.kernels LongLedger.support LongLedger.potentials
    unfold PotentialLedger.baseline PotentialLedger.additional at hcorr
    dsimp only [c] at hraw hker hsup ⊢
    linarith only [hraw,hker,hsup,hcorr]
  apply RestrictedTimeMean.exclude_long (point run) objective hi necessary
    (by dsimp only [c]; linarith only [LongLedger.long_margin])
  · intro t _
    exact ⟨(envelopeState run t).2 0,(envelopeState run t).2 1,(envelopeState run t).2 2⟩
  · intro t ht
    let η := physicalWeight c run second t
    have hweight := dualWeight_bounds (1/5) (second (TimeSupport.cell c t)).π
      (by norm_num : (1/5 : ℝ) ≤ 1/2)
    have hη : η ∈ Icc (1/5:ℝ) (4/5) :=
      ⟨hweight.1,by change dualWeight _ _ ≤ _; linarith only [hweight.2]⟩
    exact (paper_corrected_point run second ht.1).trans (paper_profile_cube (η := η) run ht.1 hη)
  · exact hglobal
  · exact occ _ _ _ run second high failed saddle init
  · exact cap

theorem certified_of_restricted_cap (hglobal : GlobalCap)
    (cap : RestrictedCap) (occ : Occupancy)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    PaperAlgorithm.Certified R C (3967/20000)
      (PaperAlgorithm.paperOutput R C Clock.long (3967/20000)) := by
  apply Update35Game.all_rational_of_exclusion _ (by norm_num) (by norm_num) R C hR hC
  convert exclude_of_restricted_cap hglobal cap occ using 1
  norm_num [threshold]

#print axioms certified_of_restricted_cap
end Feedback.Update35
