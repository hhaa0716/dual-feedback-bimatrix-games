import Feedback.PotentialAverages
import Feedback.PotentialLipschitzTracking
import Feedback.BaselineLambda

/-! The temporal head and tail errors for the baseline terms at a source time.
The affine tail correction has the unnormalized density w, half the density
used for the Q correction. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section

namespace Feedback.MatrixRun
open BaselineLambda

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Baseline gate-versus-head correction, evaluated at the unbuffered mean. -/
theorem paper_baseline_head_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    |timeMean c.S (fun t => Λ (paperBranch c z (paperBuffer c) t) (paperFullTail c z t) *
      (paperHeadMean c z t - paperBranch c z (paperBuffer c) t))| ≤
      80*ErrorLedger.h₀ c + 192*ErrorLedger.h₁ + 768*20/(c.K:ℝ) := by
  have scale := fun (k : Fin c.K) (h : k.val < 2*c.K/3) =>
    paper_head_lipschitz_scale c z hs hs' k h (M := 5) (L := 4) (by norm_num) (by norm_num)
      (fun _ hx _ hv => lambda_abs hx hv) (fun _ hx _ hy _ hv _ hw => lambda_lip hx hy hv hw)
  have h := paper_head_weighted_transfer c z hs hs' (H := Λ) (L := 4) (by norm_num)
    lambda_continuous (fun _ hx _ hv _ hw => by
      simpa only [sub_self,abs_zero,zero_add] using lambda_lip hx hx hv hw) scale
  have hd := div_le_div_of_nonneg_right (show (180:ℝ)*4*20 ≤ 768*20 by norm_num)
    (Nat.cast_nonneg c.K)
  linarith only [h,hd]

/-- The physical tail correction with density w and no probability normalization. -/
def paperBaselineTail (t : ℝ) : ℝ :=
  (1/(c.K:ℝ))*∑ k ∈ paperTailScales c, paperTailGate c k *
    (ψ (paperBranch c z k.val t) *
      (paperBranch c z (paperBuffer c) t - paperBranch c z k.val t))

theorem paperBaselineTail_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (paperBaselineTail c z) := by
  unfold paperBaselineTail
  refine continuous_const.mul (continuous_finsetSum _ ?_)
  intro k _
  have hk := paperBranch_continuous c z hs hs' k.val
  exact continuous_const.mul ((psi_continuous.comp hk).mul ((paperBranch_continuous c z hs hs' _).sub hk))

theorem paper_baseline_tail_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    |timeMean c.S (paperBaselineTail c z)| ≤
      2*ErrorLedger.h₀ c + ErrorLedger.h₁ + 6*20/(c.K:ℝ) := by
  have h0 : 0 ≤ ErrorLedger.h₀ c := (div_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (mul_nonneg c.S_pos.le (paperRate_pos 0).le)).trans (paperRate_boundary c ⟨0,c.K_pos⟩)
  have h1 : 0 ≤ ErrorLedger.h₁ := by norm_num [ErrorLedger.h₁]
  have scale := fun (k : Fin c.K) (h : paperBuffer c+20 ≤ k.val) =>
    paper_tail_lipschitz_scale c z hs hs' k h (M := 1/4) (L := 1/40) (by norm_num) (by norm_num)
      (fun _ hx => psi_abs hx) (fun x _ y _ => psi_lip x y)
  have h := paper_tail_weighted_transfer c z hs hs' psi_continuous (by positivity) (by norm_num)
    (fun _ hx => psi_abs hx) scale
  have eq : paperBaselineTail c z = fun t => paperTailCorrection c z ψ t / 2 := by
    funext t
    unfold paperBaselineTail paperTailCorrection
    ring
  have norm_eq : |timeMean c.S (paperBaselineTail c z)| =
      |timeMean c.S (paperTailCorrection c z ψ)| / 2 := by
    rw [eq]
    simp only [timeMean,intervalIntegral.integral_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  rw [norm_eq]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
    _ = (3/2)*ErrorLedger.h₀ c + (1/5)*ErrorLedger.h₁ + 6*20/(c.K:ℝ) := by ring
    _ ≤ _ := by linarith only [h0,h1]

end Feedback.MatrixRun
