import Feedback.PhysicalSupportSplit
import Feedback.Pointwise
import Feedback.PotentialCubeNames
import Feedback.PaperMomentProfile
import Feedback.PhysicalShared

/-! Before taking a time average, the physical support and its two actual
moments are bounded by the cube profile plus the six signed corrections.
All terms use the same time slice and the same dual weight. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.PotentialProfilePoint

def profileCorrection (c : ℝ → ℝ) (Z : ℝ) : ℝ :=
  let u := HeadEnvelope.headMean c
  let v := TailCoordinates.mass c
  (∫ x in (0:ℝ)..(2/3), (3/4)*paperGateFactor Z*(1/2-3*x/2)*(c x-Z)) -
    (∫ x in (0:ℝ)..(2/3), (9/32)*BaselineLambda.θf Z*(1/3-x)*(c x-Z)) +
    BaselineLambda.Λ Z v*(u-Z) +
    (∫ x in (2/3:ℝ)..1, paperTailDensity x*(BaselineLambda.ψ (c x)*(Z-c x))) +
    PotentialFunctions.P Z v*(u-Z) +
    2*(∫ x in (2/3:ℝ)..1, paperTailDensity x*(PotentialFunctions.Q .long (c x)*(Z-c x)))

/-- Expand the quadratic tail at each finite scale cell, before summation. -/
theorem tail_phi_split (a : Fin Clock.long.K → ℝ) (Z : ℝ) :
    let c := ScaleIntegrals.stepProfile a
    (∫ x in (2/3:ℝ)..1, paperTailDensity x*TailCurvature.phi Z (c x)) =
      (ErrorLedger.B .long-1/5)*(∫ x in (2/3:ℝ)..1, paperTailDensity x*(c x)^2) -
      (∫ x in (2/3:ℝ)..1, paperTailDensity x*(BaselineLambda.ψ (c x)*(Z-c x))) -
      2*(∫ x in (2/3:ℝ)..1, paperTailDensity x*(PotentialFunctions.Q .long (c x)*(Z-c x))) := by
  dsimp only
  let B := ErrorLedger.B .long
  let w := paperTailGate .long
  let F := paperTailScales .long
  have phi (y : ℝ) : TailCurvature.phi Z y = (B-1/5)*y^2 -
      BaselineLambda.ψ y*(Z-y) - 2*(PotentialFunctions.Q .long y*(Z-y)) := by
    have h := TailCurvature.half_phi_eq_cube Z y
    rw [PotentialCubeNames.tailMultiplier_eq] at h
    dsimp only [B]
    linear_combination 2*h
  have hs : (∑ k ∈ F, w k*TailCurvature.phi Z (a k)) =
      (B-1/5)*(∑ k ∈ F, w k*(a k)^2) -
      (∑ k ∈ F, w k*(BaselineLambda.ψ (a k)*(Z-a k))) -
      2*(∑ k ∈ F, w k*(PotentialFunctions.Q .long (a k)*(Z-a k))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [phi]
    ring
  rw [ScaleIntegrals.tail_test_integral .long a (TailCurvature.phi Z),
    ScaleIntegrals.tail_test_integral .long a (fun y => y^2),
    ScaleIntegrals.tail_test_integral .long a (fun y => BaselineLambda.ψ y*(Z-y)),
    ScaleIntegrals.tail_test_integral .long a (fun y => PotentialFunctions.Q .long y*(Z-y)),
    hs]
  ring

/-- The head's tilted integral with exactly the coefficient of the ODE
correction. The positive sign here becomes a subtraction when added back. -/
private theorem head_two (c : ℝ → ℝ) (Z : ℝ) :
    (∫ x in (0:ℝ)..(2/3), (9/32)*BaselineLambda.θf Z*(1/3-x)*(c x-Z)) =
      Pointwise.tilt Z*(9*Cube.gate Z/32)*
        (∫ x in (0:ℝ)..(2/3), (1/3-x)*(c x-Z)) := by
  rw [← intervalIntegral.integral_const_mul, Pointwise.tilt, PotentialCubeNames.theta_eq,
    PotentialCubeNames.gate_eq]
  apply intervalIntegral.integral_congr
  intro x _
  unfold BaselineLambda.θf
  ring

private theorem head_one (c : ℝ → ℝ) (Z : ℝ) :
    (∫ x in (0:ℝ)..(2/3), (3/4)*paperGateFactor Z*(1/2-3*x/2)*(c x-Z)) =
      ∫ x in (0:ℝ)..(2/3), HeadEnvelope.coefficientOne (Cube.gate Z) x*(c x-Z) := by
  rw [PotentialCubeNames.gate_eq]
  apply intervalIntegral.integral_congr
  intro x _
  unfold HeadEnvelope.coefficientOne
  ring

/-- Fixed-time comparison in the continuous scale coordinate. -/
theorem continuum_le_profile (a : Fin Clock.long.K → ℝ)
    (ha : ∀ i, a i ∈ Icc (1/4:ℝ) 4) (Z η : ℝ) (hη : 0 ≤ η) :
    let c := ScaleIntegrals.stepProfile a
    let f := paperGateFactor Z
    let u := HeadEnvelope.headMean c
    let v := TailCoordinates.mass c
    (∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport a f η Cube.lossFactor Cube.weightFactor x) +
      (ErrorLedger.A .long-1/4)*((f*u+v)/2) +
      (ErrorLedger.B .long-1/5)*((3/4)*f*(∫ x in (0:ℝ)..(2/3), (c x)^2) +
        (∫ x in (2/3:ℝ)..1, paperTailDensity x*(c x)^2)) ≤
      Pointwise.profileValue c Z η + profileCorrection c Z := by
  intro c f u v
  have hs := PhysicalSupportSplit.continuum_support_bound Clock.long.K_pos a ha
    (f := f) (b := Cube.lossFactor) hη (by norm_num [Cube.weightFactor] : Cube.weightFactor ≤ 1)
  let ref := ∫ x in (0:ℝ)..(2/3), c x*Support.reference (Head.headA f x) (Head.headT c f u v x)
  let saving := ∫ x in (0:ℝ)..(2/3), c x*(Support.reference (Head.headA f x) (Head.headT c f u v x) -
    Cube.weightFactor*Support.value η Cube.lossFactor (Head.headA f x) (Head.headT c f u v x))
  let gain := (3/4)*(∫ x in (2/3:ℝ)..1, c x*max (TailCoordinates.signedGain c u x) 0)
  change _ ≤ ref - saving + gain at hs
  apply (add_le_add (add_le_add hs (le_refl _)) (le_refl _)).trans_eq
  unfold Pointwise.profileValue Pointwise.supportSaving Pointwise.tailFunctional HeadEnvelope.headFunctional
    profileCorrection
  dsimp only
  rw [head_one,head_two, PotentialCubeNames.headMultiplier_eq, PotentialCubeNames.gate_eq,
    tail_phi_split a Z]
  let one := ∫ x in (0:ℝ)..(2/3), HeadEnvelope.coefficientOne f x*(c x-Z)
  let two := Pointwise.tilt Z*(9*f/32)*(∫ x in (0:ℝ)..(2/3), (1/3-x)*(c x-Z))
  let hq := ∫ x in (0:ℝ)..(2/3), (c x)^2
  let tq := ∫ x in (2/3:ℝ)..1, paperTailDensity x*(c x)^2
  let psi := ∫ x in (2/3:ℝ)..1, paperTailDensity x*(BaselineLambda.ψ (c x)*(Z-c x))
  let q := ∫ x in (2/3:ℝ)..1, paperTailDensity x*(PotentialFunctions.Q .long (c x)*(Z-c x))
  let l := BaselineLambda.Λ Z v
  let p := PotentialFunctions.P Z v
  let A := ErrorLedger.A .long
  let B := ErrorLedger.B .long
  change ref-saving+gain+(A-1/4)*((f*u+v)/2)+(B-1/5)*((3/4)*f*hq+tq) =
    (ref-one-(f*u+v)/8+two-(3*f/4*(1/5-B))*hq-saving+(gain+((B-1/5)*tq-psi-2*q))-
      (l+p)*(u-Z)+A*(f*u+v)/2) + (one-two+l*(u-Z)+psi+p*(u-Z)+2*q)
  ring

end Feedback.PotentialProfilePoint

namespace Feedback.MatrixRun
open PotentialProfilePoint

/-- Pointwise inequality for the long-clock LP path and its original first
and second moments. Only nonnegative time is used. -/
theorem paper_physical_le_profile {m n : ℕ} [Nonempty (Fin n)] {value t : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h
      (39703/200000) value)
    (second : ReferenceOutputs .long run) (ht : 0 ≤ t) :
    let c := ScaleIntegrals.stepProfile (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
    let Z := paperBranch .long run (paperBuffer .long) t
    let η := physicalWeight .long run second t
    physicalContinuum .long run second t +
        (ErrorLedger.A .long-1/4)*paperFirstMoment .long run t +
        (ErrorLedger.B .long-1/5)*paperSecondMoment .long run t ≤
      Pointwise.profileValue c Z η + profileCorrection c Z := by
  intro c Z η
  let a := fun k : Fin Clock.long.K => paperBranch .long run k.val t
  have ha (k : Fin Clock.long.K) : a k ∈ Icc (1/4:ℝ) 4 :=
    paperBranch_range .long run (by norm_num) (by norm_num) k.val ht
  have hη : 0 ≤ η := (show (0:ℝ) ≤ 1/5 by norm_num).trans
    (dualWeight_bounds _ (second (TimeSupport.cell .long t)).π (by norm_num : (1/5:ℝ) ≤ 1/2)).1
  have hloss : TimeSupport.threshold (39703/200000) = Cube.lossFactor := by
    norm_num [TimeSupport.threshold,Cube.lossFactor]
  have hscale : payoffScale (39703/200000) = Cube.weightFactor := by
    norm_num [payoffScale,Cube.weightFactor]
  rw [physicalContinuum, paperFirstMoment_profile, paperSecondMoment_profile,
    paperHeadMean_integral, paperFullTail_integral, hloss, hscale]
  exact continuum_le_profile a ha Z η hη

end Feedback.MatrixRun
