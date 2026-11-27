import Feedback.PotentialProfilePoint
import Feedback.LongLedger
import Feedback.RobustMomentDrift
import Feedback.RobustScaleIntegrability

/-! Continuum support for the inner target compared to the certified target.
The profile, gate, and common separating weight always agree. -/
noncomputable section
open Set MeasureTheory
namespace Feedback.RobustContinuum
open SlackParameters TimeSupport

private theorem b_drift :
    threshold target - threshold inner ∈ Icc (0:ℝ) (1/10^12) := by
  constructor <;> norm_num [threshold,SlackParameters.inner,target]

private theorem scale_order :
    0 ≤ payoffScale inner ∧ payoffScale inner ≤ payoffScale target ∧ payoffScale target ≤ 1 := by
  norm_num [payoffScale,SlackParameters.inner,target]

/-- Only the row coefficient needs an upper bound, since the common support
subtracts the smaller of its two coordinate penalties. The column coefficient
may have either sign and any magnitude. -/
theorem support_drift {η U V C : ℝ} (hη : η ∈ Icc (1/5:ℝ) (4/5))
    (hU : U ≤ 2) (hC : C ∈ Icc (0:ℝ) 4) :
    C*(payoffScale inner*Support.value η (threshold inner) U V) ≤
      C*(payoffScale target*Support.value η (threshold target) U V)+1/10^10 := by
  let M := min (max U 0/(1-η)) (max V 0/η)
  have he : 0 < η := by linarith [hη.1]
  have he' : 0 < 1-η := by linarith [hη.2]
  have hM : 0 ≤ M := le_min (div_nonneg (le_max_right _ _) he'.le)
    (div_nonneg (le_max_right _ _) he.le)
  have hM' : M ≤ 10 := (min_le_left _ _).trans ((div_le_iff₀ he').mpr (by
    have hmax : max U 0 ≤ 2 := max_le hU (by norm_num)
    linarith only [hmax,hη.2]))
  have hvt : 0 ≤ Support.value η (threshold target) U V := by
    have h := Support.bound (U:=U) (V:=V) he (by linarith : η < 1)
      (b:=threshold target) (X:=0) (Y:=0) (by
        norm_num [Support.feasible,threshold,target])
    simpa using h
  have hdiff : Support.value η (threshold inner) U V =
      Support.value η (threshold target) U V + (threshold target-threshold inner)*M := by
    unfold Support.value M
    ring
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right scale_order.2.1 hvt) hC.1
  have hck : C*payoffScale inner ≤ 4 :=
    (mul_le_mul hC.2 (scale_order.2.1.trans scale_order.2.2) scale_order.1 (by norm_num)).trans_eq
      (mul_one _)
  have hr := mul_le_mul b_drift.2 hM' hM (by norm_num : (0:ℝ) ≤ 1/10^12)
  have h2 := mul_le_mul hck hr (mul_nonneg b_drift.1 hM) (by norm_num : (0:ℝ) ≤ 4)
  rw [hdiff]
  linarith only [h1,h2]

theorem integrand_drift {K : ℕ} (hK : 0 < K) (A : Fin K → ℝ)
    (hA : ∀ i, A i ∈ Icc (1/4:ℝ) 4) {f η x : ℝ}
    (hf : f ∈ Icc (0:ℝ) 2) (hη : η ∈ Icc (1/5:ℝ) (4/5)) (hx : x ∈ Icc (0:ℝ) 1) :
    ScaleIntegrals.continuumSupport A f η (threshold inner) (payoffScale inner) x ≤
      ScaleIntegrals.continuumSupport A f η (threshold target) (payoffScale target) x+1/10^10 := by
  have hC := (TailCoordinates.stepProfile_range hK hA).2 x hx
  unfold ScaleIntegrals.continuumSupport
  apply support_drift hη _ ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans hC.1, hC.2⟩
  split_ifs
  · have h := mul_le_mul_of_nonneg_left
      (show 1-3*x/2 ≤ 1 by linarith only [hx.1]) (show 0 ≤ 3/4*f by linarith [hf.1])
    linarith only [h,hf.2]
  · norm_num

theorem integral_drift {K : ℕ} (hK : 0 < K) (A : Fin K → ℝ)
    (hA : ∀ i, A i ∈ Icc (1/4:ℝ) 4) {f η : ℝ}
    (hf : f ∈ Icc (0:ℝ) 2) (hη : η ∈ Icc (1/5:ℝ) (4/5)) :
    (∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport A f η (threshold inner) (payoffScale inner) x) ≤
      (∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport A f η (threshold target) (payoffScale target) x)
        + 1/10^10 := by
  have hi := RobustScaleIntegrability.support hK A hA f η (threshold inner) (payoffScale inner)
  have ht := RobustScaleIntegrability.support hK A hA f η (threshold target) (payoffScale target)
  have h := intervalIntegral.integral_mono_on zero_le_one hi
    (ht.add (intervalIntegrable_const (c := (1/10^10:ℝ)))) (fun x hx => integrand_drift hK A hA hf hη hx)
  change _ ≤ ∫ x in (0:ℝ)..1,
    ScaleIntegrals.continuumSupport A f η (threshold target) (payoffScale target) x + 1/10^10 at h
  simpa only [intervalIntegral.integral_add ht intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul] using h

end Feedback.RobustContinuum

namespace Feedback.MatrixRun
open SlackParameters TimeSupport PotentialProfilePoint

/-- The source integral from the inner run evaluated against the outer target,
with its actual filters, gate and second-LP weight on both sides. -/
theorem robust_physical_continuum {m n : ℕ} [Nonempty (Fin n)] {value : ℝ} (c : Clock)
    (run : MatrixRun m n c.K c.T (c.D m) c.h inner value)
    (second : ReferenceOutputs c run) {t : ℝ} (ht : 0 ≤ t) :
    physicalContinuum c run second t ≤
      (∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport (fun i : Fin c.K => paperBranch c run i.val t)
        (paperGateFactor (paperBranch c run (paperBuffer c) t)) (physicalWeight c run second t)
        (threshold target) (payoffScale target) x) + 1/10^10 := by
  have hη := dualWeight_bounds (1/5) (second (TimeSupport.cell c t)).π (by norm_num : (1/5:ℝ) ≤ 1/2)
  have hgate := paperGateFactor_range (paperBranch c run (paperBuffer c) t)
  exact RobustContinuum.integral_drift c.K_pos _ (fun i => paperBranch_range c run
    thresholds.1 (by norm_num [SlackParameters.inner,target]) i.val ht) ⟨zero_le_one.trans hgate.1,hgate.2.trans (by norm_num)⟩
    ⟨hη.1,by change dualWeight _ _ ≤ _; linarith only [hη.2]⟩

/-- The profile envelope for the certified target applies to the actual inner
run. The support drift and the drift of the two moment coefficients are the
only additional pointwise charges. -/
theorem robust_physical_le_profile {m n : ℕ} [Nonempty (Fin n)] {value t : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h inner value)
    (second : ReferenceOutputs .long run) (ht : 0 ≤ t) :
    let c := ScaleIntegrals.stepProfile (fun k : Fin Clock.long.K => paperBranch .long run k.val t)
    let Z := paperBranch .long run (paperBuffer .long) t
    let η := physicalWeight .long run second t
    physicalContinuum .long run second t +
        (clipA inner-1/4)*paperFirstMoment .long run t +
        (clipB inner-1/5)*paperSecondMoment .long run t ≤
      Pointwise.profileValue c Z η + profileCorrection c Z + 2/10^10 := by
  intro c Z η
  let a := fun k : Fin Clock.long.K => paperBranch .long run k.val t
  have hA (k : Fin Clock.long.K) : a k ∈ Icc (1/4:ℝ) 4 :=
    paperBranch_range .long run thresholds.1 (by norm_num [SlackParameters.inner,target]) k.val ht
  have hη : 0 ≤ η := (by norm_num : (0:ℝ) ≤ 1/5).trans
    (dualWeight_bounds _ (second (TimeSupport.cell .long t)).π (by norm_num : (1/5:ℝ) ≤ 1/2)).1
  let F := ∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport a (paperGateFactor Z) η
    (threshold target) (payoffScale target) x
  have hsup : physicalContinuum .long run second t ≤ F + 1/10^10 :=
    robust_physical_continuum .long run second ht
  have hout : F + (clipA target-1/4)*paperFirstMoment .long run t +
      (clipB target-1/5)*paperSecondMoment .long run t ≤
      Pointwise.profileValue c Z η + profileCorrection c Z := by
    have hl : threshold target = Cube.lossFactor := by norm_num [threshold,target,Cube.lossFactor]
    have hk : payoffScale target = Cube.weightFactor := by norm_num [payoffScale,target,Cube.weightFactor]
    have ha : clipA target = ErrorLedger.A .long := LongLedger.coefficients.1
    have hb : clipB target = ErrorLedger.B .long := LongLedger.coefficients.2
    dsimp only [F]
    rw [hl,hk,ha,hb,paperFirstMoment_profile,paperSecondMoment_profile,paperHeadMean_integral,paperFullTail_integral]
    exact continuum_le_profile a hA Z η hη
  have hdiff := (abs_le.mp (RobustMomentDrift.pointwise .long run ht)).2
  linarith only [hsup, hout, hdiff]

end Feedback.MatrixRun
