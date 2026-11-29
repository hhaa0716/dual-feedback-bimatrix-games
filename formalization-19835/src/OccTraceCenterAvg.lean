import OccTraceBackward
import OccKernelPhysical

/-! Averaging the tracking errors of the actual discrete branches. -/
noncomputable section
namespace Feedback.OccTrace
open OccKernel
open scoped BigOperators

theorem center_from_branch_tracking {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value) (hm : 0 < m)
    (a : Fin m → ℝ) (t d : ℕ) (f : Signal)
    (htk : ∀ k : Fin c.K,
      |rowPay (z.branch k.val (t-d)) a - G c k f d| ≤ (c.T:ℝ)*c.eps m) :
    |rowPay (pastX z t d) a - (rowPay z.anchor a/4 + (3/4)*W c f d)| ≤ 1/1000000000 := by
  let _ : NeZero c.K := ⟨c.K_pos.ne'⟩
  let u (k : Fin c.K) := rowPay (z.branch k.val (t-d)) a
  let v (k : Fin c.K) := G c k f d
  have hcenter : rowPay (pastX z t d) a = rowPay z.anchor a/4+(3/4)*meanRank u := by
    unfold pastX x bankCenter
    rw [rowPay_anchor]
    change _ + 3/(4*(c.K:ℝ))*(∑ k, u k) = _ + (3/4)*((∑ k, u k)/(c.K:ℝ))
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have herror : |meanRank u - meanRank v| ≤ (c.T:ℝ)*c.eps m := by
    rw [meanRank_sub]
    exact (abs_meanRank_le _).trans ((meanRank_mono htk).trans (meanRank_const _).le)
  rw [hcenter]
  change |rowPay z.anchor a/4 + 3/4*meanRank u - (rowPay z.anchor a/4+3/4*meanRank v)| ≤ _
  rw [show rowPay z.anchor a/4 + 3/4*meanRank u - (rowPay z.anchor a/4+3/4*meanRank v) =
      3/4*(meanRank u-meanRank v) by ring, abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 3/4 by norm_num)]
  have hmu : c.mu/200 ≤ 1/1000000000 := by cases c <;> norm_num [Clock.mu]
  linarith only [herror, c.total_round_error hm, hmu, abs_nonneg (meanRank u-meanRank v)]

end Feedback.OccTrace
