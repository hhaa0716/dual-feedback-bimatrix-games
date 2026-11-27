import Feedback.PaperLowerProject
import Feedback.PaperMomentLower

open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback
noncomputable section
namespace MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Linear and quadratic source terms with the coefficients of the raw
Volterra separation. The extra boundary costs arise from the omitted initial
response in the two causal integrals. -/
theorem paper_source_lower_bounds (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    (1/4)*timeMean c.S (paperFirstMoment c z) - 6*ErrorLedger.h₀ c - 3*ErrorLedger.h₁ ≤
      (1/4)*timeMean c.S (paperSourceMass c z) ∧
    (1/5)*timeMean c.S (paperSecondMoment c z) - 15*ErrorLedger.h₀ c - 5*ErrorLedger.h₁ ≤
      (1/5)*timeMean c.S (paperSourceSlopeMass c z) := by
  let X (k : Fin c.K) := paperBranch c z k.val
  let g := momentGate c z
  let a := heldSlope c z
  let b := timeMean c.S a
  let H := ErrorLedger.h₀ c + ErrorLedger.h₁
  have hX (k : Fin c.K) : Continuous (X k) := paperBranch_continuous c z hs hs' _
  have hG (k : Fin c.K) : Continuous (g k) := momentGate_continuous c z hs hs' _
  have hai := heldSlope_intervalIntegrable c z hs hs'
  have hga (k : Fin c.K) (t : ℝ) : g k t * a t ≤ 12 :=
    (mul_le_mul (momentGate_range c z k t).2 (heldSlope_range c z hs hs' t).2
      (heldSlope_range c z hs hs' t).1 (by norm_num)).trans_eq (by norm_num)
  have hb := heldSlope_mean_range c z hs hs'
  change b ∈ Icc (1/4) 4 at hb
  have lower := paper_filter_lower_bounds c z hs hs'
  have hl := lower_project c z hs hs' (fun _ => 1) 1 (12*H) 12
    (fun _ _ => 1) (fun k t => g k t*X k t) (fun _ => continuous_const)
    (fun k => ((hG k).mul (hX k)).intervalIntegrable _ _) (fun _ => intervalIntegrable_const)
    (fun k t _ => by
      have rev := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t)
        (impulse (paperRate k.val) 0) t
      simp only [sub_self,sub_zero] at rev
      simpa only [mul_one,one_mul,impulse,sub_zero] using rev.trans (impulse_mass (paperRate k.val) 0 t))
    (by norm_num) (fun k t => by simpa only [mul_one] using hga k t)
    (fun k => by simpa only [mul_one,mul_sub,g,X,a,H] using (lower k).1)
  simp only [mul_one] at hl
  have hq := lower_project c z hs hs' a b (24*H) 48 X (fun k t => g k t * X k t^2) hX
    (fun k => ((hG k).mul ((hX k).pow 2)).intervalIntegrable _ _) (fun t => hai 0 t)
    (fun k t _ => by
      change _ = expFilter (paperRate k.val) b a t - _
      rw [← filterConvolution_eq_expFilter, filterConvolution]
      ring)
    (by norm_num)
    (fun k t => (mul_le_mul (hga k t) hb.2 (le_trans (by norm_num) hb.1) (by norm_num)).trans_eq (by norm_num))
    (fun k => by simpa only [mul_sub,mul_assoc,g,X,a,H] using (lower k).2)
  change timeMean c.S (paperFirstMoment c z) - 12*H - 12*ErrorLedger.h₀ c ≤
    timeMean c.S (paperSourceMass c z) at hl
  change timeMean c.S (paperSecondMoment c z) - 24*H - 48*ErrorLedger.h₀ c ≤
    timeMean c.S (paperSourceSlopeMass c z) at hq
  have ht0 : 0 ≤ ErrorLedger.h₀ c := by
    unfold ErrorLedger.h₀
    exact div_nonneg zero_le_one ((show (0:ℝ) ≤ 2^30 by norm_num).trans c.scale_lower)
  have ht1 : 0 ≤ ErrorLedger.h₁ := by norm_num [ErrorLedger.h₁]
  dsimp only [H] at hl hq
  constructor <;> linarith only [hl,hq,ht0,ht1]

end MatrixRun
end
end Feedback
