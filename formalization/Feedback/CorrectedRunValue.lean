import Feedback.PhysicalShared
import Feedback.PaperMoments
import Feedback.PotentialTotals

/-! An integrable finite-run quantity to which a pointwise cube bound
can be applied before taking the time average. -/
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun
noncomputable section

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] {value : ℝ}
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h (39703/200000) value)
    (second : ReferenceOutputs .long run)

def correctedRunValue (t : ℝ) :=
  physicalContinuum .long run second t +
    (ErrorLedger.A .long-1/4)*paperFirstMoment .long run t +
    (ErrorLedger.B .long-1/5)*paperSecondMoment .long run t - paperSixCorrections .long run t

theorem correctedRunValue_integrable (failed : ReferenceFails .long run second) :
    IntervalIntegrable (correctedRunValue run second) volume 0 Clock.long.S := by
  have h := physical_continuum_integrable .long run (by norm_num) (by norm_num) second failed
  obtain ⟨i,j⟩ := paperMoment_integrable .long run (by norm_num) (by norm_num)
  have k : IntervalIntegrable (paperSixCorrections .long run) volume 0 Clock.long.S :=
    (paperSixCorrections_continuous .long run (by norm_num) (by norm_num)).intervalIntegrable _ _
  exact ((h.add (i.const_mul _)).add (j.const_mul _)).sub k

theorem paper_corrected_mean (failed : ReferenceFails .long run second) :
    timeMean Clock.long.S (physicalContinuum .long run second) +
      (ErrorLedger.A .long-1/4)*timeMean Clock.long.S (paperFirstMoment .long run) +
      (ErrorLedger.B .long-1/5)*timeMean Clock.long.S (paperSecondMoment .long run) ≤
    timeMean Clock.long.S (correctedRunValue run second) +
      PotentialLedger.baseline .long + PotentialLedger.additional .long := by
  have h := physical_continuum_integrable .long run (by norm_num) (by norm_num) second failed
  obtain ⟨i,j⟩ := paperMoment_integrable .long run (by norm_num) (by norm_num)
  have k : IntervalIntegrable (paperSixCorrections .long run) volume 0 Clock.long.S :=
    (paperSixCorrections_continuous .long run (by norm_num) (by norm_num)).intervalIntegrable _ _
  let a := ErrorLedger.A .long-1/4
  let b := ErrorLedger.B .long-1/5
  have it : IntervalIntegrable (fun t => a*paperFirstMoment .long run t) volume 0 Clock.long.S := i.const_mul _
  have jt : IntervalIntegrable (fun t => b*paperSecondMoment .long run t) volume 0 Clock.long.S := j.const_mul _
  have eq : timeMean Clock.long.S (correctedRunValue run second) =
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
  linarith only [paper_six_corrections .long run (by norm_num) (by norm_num)]

end
end Feedback.MatrixRun
