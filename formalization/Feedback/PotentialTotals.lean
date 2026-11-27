import Feedback.PotentialLedger
import Feedback.BaselineHead
import Feedback.BaselineAverage

/-! The reference proof's four corrections and the paper's two additional
potentials, applied to the same finite bank and clipped slope. -/
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Feedback.MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def paperHeadCorrection (H : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let Z := paperBranch c z (paperBuffer c) t
  H Z (paperFullTail c z t) * (paperHeadMean c z t-Z)

def paperSixCorrections : ℝ → ℝ :=
  paperBaselineHeadOne c z - paperBaselineHeadTwo c z +
    paperHeadCorrection c z BaselineLambda.Λ + paperBaselineTail c z +
    paperHeadCorrection c z PotentialFunctions.P + paperTailPotential c z

private theorem hc_fun (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {H : ℝ → ℝ → ℝ}
    (hH : Continuous (fun p : ℝ × ℝ => H p.1 p.2)) : Continuous (paperHeadCorrection c z H) := by
  have hz := paperBranch_continuous c z hs hs' (paperBuffer c)
  have hv := paperFullTail_continuous c z hs hs'
  exact (hH.comp (hz.prodMk hv)).mul ((paperHeadMean_continuous c z hs hs').sub hz)

private theorem P_continuous : Continuous (fun v : ℝ × ℝ => PotentialFunctions.P v.1 v.2) :=
  (PotentialFunctions.p₁_continuous.comp continuous_fst).add
    (PotentialFunctions.p₂_continuous.comp continuous_snd)

theorem paperSixCorrections_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (paperSixCorrections c z) := by
  have h1 := paperBaselineHeadOne_continuous c z hs hs'
  have h2 := paperBaselineHeadTwo_continuous c z hs hs'
  have hl := hc_fun c z hs hs' BaselineLambda.lambda_continuous
  have hpsi := paperBaselineTail_continuous c z hs hs'
  have hp := hc_fun c z hs hs' P_continuous
  have hq := paperTailCorrection_continuous c z hs hs' (PotentialFunctions.Q_continuous c)
  exact ((((h1.sub h2).add hl).add hpsi).add hp).add hq

theorem paper_six_corrections (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    timeMean c.S (paperSixCorrections c z) ≤ PotentialLedger.baseline c + PotentialLedger.additional c := by
  have hh := paper_baseline_head_means c z hs hs'
  exact PotentialLedger.correction_estimate c
    ((paperBaselineHeadOne_continuous c z hs hs').intervalIntegrable _ _)
    ((paperBaselineHeadTwo_continuous c z hs hs').intervalIntegrable _ _)
    ((hc_fun c z hs hs' BaselineLambda.lambda_continuous).intervalIntegrable _ _)
    ((paperBaselineTail_continuous c z hs hs').intervalIntegrable _ _)
    ((hc_fun c z hs hs' P_continuous).intervalIntegrable _ _)
    ((paperTailCorrection_continuous c z hs hs' (PotentialFunctions.Q_continuous c)).intervalIntegrable _ _)
    hh.1 hh.2 (paper_baseline_head_mean c z hs hs') (paper_baseline_tail_mean c z hs hs')
    (paper_head_potential_mean c z hs hs') (paper_tail_potential_mean c z hs hs')

end Feedback.MatrixRun
