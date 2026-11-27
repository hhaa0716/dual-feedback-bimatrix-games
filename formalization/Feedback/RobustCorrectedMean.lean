import Feedback.CorrectedRunValue
import Feedback.SlackParameters

/-! At the inner stopping threshold, the two raw moment coefficients are
computed at that same threshold. The six filters still use the long clock. -/
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Feedback.MatrixRun
open SlackParameters

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] {value : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h inner value)
    (second : ReferenceOutputs .long run)

def robustCorrectedRunValue (t : ℝ) :=
  physicalContinuum .long run second t +
    (clipA inner-1/4)*paperFirstMoment .long run t +
    (clipB inner-1/5)*paperSecondMoment .long run t - paperSixCorrections .long run t

private theorem inner_hi : SlackParameters.inner ≤ (1/5:ℝ) := thresholds.2.1.le.trans (by norm_num [target])

theorem robustCorrectedRunValue_integrable (failed : ReferenceFails .long run second) :
    IntervalIntegrable (robustCorrectedRunValue run second) volume 0 Clock.long.S := by
  have h := physical_continuum_integrable .long run thresholds.1 inner_hi second failed
  obtain ⟨i,j⟩ := paperMoment_integrable .long run thresholds.1 inner_hi
  have k : IntervalIntegrable (paperSixCorrections .long run) volume 0 Clock.long.S :=
    (paperSixCorrections_continuous .long run thresholds.1 inner_hi).intervalIntegrable _ _
  exact ((h.add (i.const_mul _)).add (j.const_mul _)).sub k

theorem robust_corrected_mean (failed : ReferenceFails .long run second) :
    timeMean Clock.long.S (physicalContinuum .long run second) +
      (clipA inner-1/4)*timeMean Clock.long.S (paperFirstMoment .long run) +
      (clipB inner-1/5)*timeMean Clock.long.S (paperSecondMoment .long run) ≤
    timeMean Clock.long.S (robustCorrectedRunValue run second) +
      PotentialLedger.baseline .long + PotentialLedger.additional .long := by
  have h := physical_continuum_integrable .long run thresholds.1 inner_hi second failed
  obtain ⟨i,j⟩ := paperMoment_integrable .long run thresholds.1 inner_hi
  have k : IntervalIntegrable (paperSixCorrections .long run) volume 0 Clock.long.S :=
    (paperSixCorrections_continuous .long run thresholds.1 inner_hi).intervalIntegrable _ _
  let a := clipA inner-1/4
  let b := clipB inner-1/5
  have it : IntervalIntegrable (fun t => a*paperFirstMoment .long run t) volume 0 Clock.long.S := i.const_mul _
  have jt : IntervalIntegrable (fun t => b*paperSecondMoment .long run t) volume 0 Clock.long.S := j.const_mul _
  have eq : timeMean Clock.long.S (robustCorrectedRunValue run second) =
      timeMean Clock.long.S (physicalContinuum .long run second) +
      a*timeMean Clock.long.S (paperFirstMoment .long run) +
      b*timeMean Clock.long.S (paperSecondMoment .long run) - timeMean Clock.long.S (paperSixCorrections .long run) := by
    unfold timeMean
    change (∫ t in (0:ℝ)..Clock.long.S, physicalContinuum .long run second t +
      a*paperFirstMoment .long run t + b*paperSecondMoment .long run t -
      paperSixCorrections .long run t) / _ = _
    rw [intervalIntegral.integral_sub ((h.add it).add jt) k,
      intervalIntegral.integral_add (h.add it) jt, intervalIntegral.integral_add h it,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  rw [eq]
  dsimp only [a,b]
  linarith only [paper_six_corrections .long run thresholds.1 inner_hi]

end Feedback.MatrixRun
