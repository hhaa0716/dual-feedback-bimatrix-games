import Feedback.HeadFunctional
import Feedback.HeadBudget
import Feedback.PointwiseAlgebra
import Feedback.TailFiniteProfile
import Feedback.TailBudget
import Feedback.Cube.HeadGainBridge

/-! Physical-coordinate pointwise reduction, with one source time and a
single common separating weight. -/
noncomputable section
namespace Feedback.Pointwise
open MeasureTheory Set HeadEnvelope

def tilt (z : ℝ) := min (1/2) (4*Cube.posPart (z-3/4))

def supportSaving (c : ℝ → ℝ) (z u v η : ℝ) :=
  let f := Cube.gate z
  ∫ x in (0:ℝ)..L, c x*(Support.reference (Head.headA f x) (Head.headT c f u v x) -
    Cube.weightFactor * Support.value η Cube.lossFactor (Head.headA f x) (Head.headT c f u v x))

def tailFunctional (c : ℝ → ℝ) (z u : ℝ) :=
  3/4*(∫ x in (2/3:ℝ)..1, c x*max (TailCoordinates.signedGain c u x) 0) +
    (∫ x in (2/3:ℝ)..1, paperTailDensity x*TailCurvature.phi z (c x))

def profileValue (c : ℝ → ℝ) (z η : ℝ) :=
  let u := headMean c
  let v := TailCoordinates.mass c
  let f := Cube.gate z
  headFunctional c f (tilt z) (ErrorLedger.B .long) z u v - supportSaving c z u v η +
    tailFunctional c z u - Cube.headMultiplier z v*(u-z) + ErrorLedger.A .long*(f*u+v)/2

/-- No state coordinates or variance-bin witnesses are supplied: they are
derived from this bounded physical profile. -/
theorem profile_le {c : ℝ → ℝ} {z η : ℝ}
    (hc : Measurable c) (hr : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Icc (1/4) 4)
    (hz : z ∈ Icc (1/4:ℝ) 4) (hη : η ∈ Icc (1/5:ℝ) (4/5)) :
    profileValue c z η ≤ Cube.finalObjective z (headMean c) (TailCoordinates.mass c) := by
  let u := headMean c
  let v := TailCoordinates.mass c
  let f := Cube.gate z
  have hh (t : ℝ) (ht : t ∈ Icc 0 L) := hr t ⟨ht.1,ht.2.trans (by norm_num)⟩
  have ht (t : ℝ) (hp : t ∈ Icc (2/3:ℝ) 1) := hr t ⟨le_trans (by norm_num) hp.1,hp.2⟩
  have hci : IntervalIntegrable c volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top hc.aestronglyMeasurable 4
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hx
    have ht' := hh t ⟨hx.1.le,hx.2⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [ht'.1] : 0 ≤ c t)]
    exact ht'.2
  obtain ⟨ubox,vbox⟩ : u ∈ Icc (1/4:ℝ) 4 ∧ v ∈ Icc (1/4:ℝ) 4 :=
    TailCoordinates.physical_means_range hc hr
  have hI := energy_nonneg (deviation c)
  let I := energy (deviation c)
  let i := Cube.containingBin I
  have ha : IntervalIntegrable (deviation c) volume 0 L := intervalIntegrable_const.sub hci
  have haa := Head.interval_sq_of_bound (by norm_num : (0:ℝ) ≤ L) ha (C := 4) (by
    intro t h
    change |u-c t| ≤ 4
    obtain ⟨l,r⟩ := hh t h
    exact abs_le.mpr ⟨by linarith [ubox.1],by linarith [ubox.2]⟩)
  have cap : I ≤ Cube.varianceCap u := by
    simpa only [Cube.varianceCap,Cube.posPart,max_eq_right (sub_nonneg.mpr ubox.1),
      max_eq_right (sub_nonneg.mpr ubox.2)] using variance_cap hci haa hh
  obtain ⟨dI,Ie⟩ := Cube.containingBin_bounds hI cap
  have hbinStart (j : Fin 6) : 0 ≤ Cube.binStart j.val := by
    fin_cases j <;> norm_num [Cube.binStart]
  have hd := hbinStart i
  have hm : (∫ x in (0:ℝ)..L, c x) = L*u := (length_times_mean c).symm
  have hW := HeadBudget.cube_variance (z := z) hci (fun x h => (hh x h).1) ubox.1 vbox.1
  have hhead := full_head z hci hh (by linarith [ubox.1] : 0 ≤ u) (by linarith [vbox.1] : 0 ≤ v)
    rfl (by linarith [(Cube.gate_bounds z).1] : 0 < f)
    (by norm_num [ErrorLedger.B] : ErrorLedger.B .long < 1/5) hd dI hW
  have hi' : (∫ x in (0:ℝ)..L, (c x-u)^2) = I := by
    apply intervalIntegral.integral_congr
    intro x _
    change (c x-u)^2 = (u-c x)^2
    ring
  have hgain := Cube.binGain_sub_credit_le (z := z) (u := u) (v := v) i
    (by linarith [ubox.1]) (by linarith [vbox.1])
    hci hh hm (hi'.trans_le Ie) hη.1 hη.2
  change Cube.binGain z u v i-_ ≤ supportSaving c z u v η at hgain
  have htail := TailCoordinates.physical_reduction hz ubox hc ht
  have htb : tailFunctional c z u ≤ TailCurvature.phi z v/2 + Cube.tailBound u v := by
    rw [← TailCurvature.tail_bound_eq_cube (by linarith [ubox.1] : 0 ≤ u)
      (by linarith [vbox.1] : 0 < v)]
    exact htail
  rw [TailCurvature.half_phi_eq_cube] at htb
  exact PointwiseAlgebra.combine (z := z) (i := i) (by linarith [ubox.1] : 0 ≤ u)
    (dI.trans cap) hhead hgain htb

end Feedback.Pointwise

namespace Feedback.MatrixRun
open Set Feedback.Pointwise

/-- The profile enters the cube at every nonnegative source time on the
actual long-clock bank initialized at the mean clipped slope. -/
theorem paper_pointwise {m n : ℕ} {value t η : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h
      (39703/200000) value)
    (ht : 0 ≤ t) (hη : η ∈ Icc (1/5:ℝ) (4/5)) :
    let c := ScaleIntegrals.stepProfile (fun i : Fin Clock.long.K => paperBranch .long run i.val t)
    let z := paperBranch .long run (paperBuffer .long) t
    profileValue c z η ≤ Cube.finalObjective z (HeadEnvelope.headMean c) (TailCoordinates.mass c) := by
  intro c z
  obtain ⟨hc,hr⟩ := TailCoordinates.stepProfile_range Clock.long.K_pos
    (fun i : Fin Clock.long.K => paperBranch_range .long run (by norm_num) (by norm_num) i.val ht)
  exact profile_le hc hr (paperBranch_range .long run (by norm_num) (by norm_num) _ ht) hη

/-- Outside physical time the initial bank gives a total state for the
time-integration interface. Its coordinates on [0,S] are the actual ones. -/
def envelopeState {m n : ℕ} {value : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h
      (39703/200000) value) (t : ℝ) : CubePoint := by
  let τ := max t 0
  have ht : 0 ≤ τ := le_max_right _ _
  let A := fun i : Fin Clock.long.K => paperBranch .long run i.val τ
  let c := ScaleIntegrals.stepProfile A
  let z := paperBranch .long run (paperBuffer .long) τ
  refine ⟨![z,HeadEnvelope.headMean c,TailCoordinates.mass c], ?_⟩
  have hA (i : Fin Clock.long.K) : A i ∈ Icc (1/4:ℝ) 4 :=
    paperBranch_range .long run (by norm_num) (by norm_num) i.val ht
  obtain ⟨hc,hr⟩ := TailCoordinates.stepProfile_range Clock.long.K_pos hA
  obtain ⟨hu,hv⟩ := TailCoordinates.physical_means_range hc hr
  have hz := paperBranch_range .long run (by norm_num) (by norm_num) (paperBuffer .long) ht
  intro i
  fin_cases i
  · exact hz
  · exact hu
  · exact hv

def cubeValue (p : CubePoint) := Cube.finalObjective (p.1 0) (p.1 1) (p.1 2)

/-- Pointwise estimate of the physical functional against the actual
three-coordinate state accepted by AnalyticEstimates.envelope. -/
theorem paper_profile_cube {m n : ℕ} {value t η : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h
      (39703/200000) value)
    (ht : 0 ≤ t) (hη : η ∈ Icc (1/5:ℝ) (4/5)) :
    let c := ScaleIntegrals.stepProfile (fun i : Fin Clock.long.K => paperBranch .long run i.val t)
    let z := paperBranch .long run (paperBuffer .long) t
    profileValue c z η ≤ cubeValue (envelopeState run t) := by
  change _ ≤ Cube.finalObjective (paperBranch .long run (paperBuffer .long) (max t 0))
    (HeadEnvelope.headMean (ScaleIntegrals.stepProfile
      fun i : Fin Clock.long.K => paperBranch .long run i.val (max t 0)))
    (TailCoordinates.mass (ScaleIntegrals.stepProfile
      fun i : Fin Clock.long.K => paperBranch .long run i.val (max t 0)))
  rw [max_eq_left ht]
  exact paper_pointwise run ht hη

end Feedback.MatrixRun
