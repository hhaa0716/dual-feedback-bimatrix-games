import Feedback.PaperMoments

/-! Lower temporal moment bounds, used when the source terms have negative
coefficients in the raw separation inequality. -/
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback
noncomputable section

private theorem backward_boundary {g V d : ℝ → ℝ} {S ρ D B : ℝ}
    (hS : 0 < S) (hρ : 0 < ρ)
    (hV : ∀ t ∈ uIcc 0 S, V t ∈ Icc 0 B)
    (hg : ∀ t ∈ uIcc 0 S, g t ∈ Icc 0 3)
    (hD : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → |deriv g t| ≤ D)
    (hid : ρ * (∫ t in (0:ℝ)..S, d t) =
      g S * V S - g 0 * V 0 - ∫ t in (0:ℝ)..S, deriv g t * V t) :
    -(3*B + D*B*S)/(S*ρ) ≤ timeMean S d := by
  have bd := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := (0:ℝ)) (b := S) (f := fun t => deriv g t * V t) (C := D*B) (by
      filter_upwards [hD] with t h ht
      specialize h (uIoc_subset_uIcc ht)
      obtain ⟨hl,hu⟩ := hV t (uIoc_subset_uIcc ht)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl]
      exact mul_le_mul h hu hl ((abs_nonneg _).trans h))
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hS] at bd
  have h0 := mul_le_mul (hg 0 left_mem_uIcc).2 (hV 0 left_mem_uIcc).2
    (hV 0 left_mem_uIcc).1 (by norm_num)
  have h1 := mul_nonneg (hg S right_mem_uIcc).1 (hV S right_mem_uIcc).1
  have hint : -(3*B+D*B*S) ≤ ρ * ∫ t in (0:ℝ)..S, d t := by
    linarith only [h0,h1,(abs_le.mp bd).2,hid]
  unfold timeMean
  apply (div_le_div_iff₀ (mul_pos hS hρ) hS).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hint hS.le]

namespace MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem paper_filter_lower_bounds (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K) :
    -(12*(ErrorLedger.h₀ c + ErrorLedger.h₁)) ≤
      timeMean c.S (fun t => momentGate c z k t * (heldSlope c z t - paperBranch c z k.val t)) ∧
    -(24*(ErrorLedger.h₀ c + ErrorLedger.h₁)) ≤
      timeMean c.S (fun t => momentGate c z k t *
        (heldSlope c z t * paperBranch c z k.val t - paperBranch c z k.val t ^ 2)) := by
  let α := paperRate k.val
  let β := paperRate (paperBuffer c)
  let D := gateDerivativeBound c k β
  have hα : 0 < α := paperRate_pos _
  have hβ : 0 < β := paperRate_pos _
  have hr := paperBranch_regular c z hs hs' k.val
  have hb := (paperBranch_regular c z hs hs' (paperBuffer c)).1
  have hg := paperGate_ac c k hb
  have hd := paperGate_deriv_bound c k c.S_pos hβ.le hb (paperBranch_deriv_bound c z hs hs' _)
  have hV (t : ℝ) (ht : t ∈ uIcc 0 c.S) : paperBranch c z k.val t ∈ Icc 0 4 := by
    have h := paperBranch_range c z hs hs' k.val ((uIcc_of_le c.S_pos.le ▸ ht).1)
    exact ⟨le_trans (by norm_num) h.1,h.2⟩
  have hsV (t : ℝ) (ht : t ∈ uIcc 0 c.S) : paperBranch c z k.val t ^ 2 ∈ Icc 0 16 := by
    refine ⟨sq_nonneg _,?_⟩
    have := hV t ht
    nlinarith [mul_nonneg (sub_nonneg.mpr this.2) (show 0 ≤ 4+paperBranch c z k.val t by linarith [this.1])]
  have h1 := backward_boundary c.S_pos hα hV (fun t _ => momentGate_range c z k t) hd
    (first_filter_moment hr.1 hg hr.2)
  have h2 := backward_boundary c.S_pos (mul_pos (by norm_num : (0:ℝ) < 2) hα)
    (V := fun t => paperBranch c z k.val t^2) hsV (fun t _ => momentGate_range c z k t) hd
    (second_filter_moment hr.1 hg hr.2)
  have h0 := paperRate_boundary c k
  change 1/(c.S*α) ≤ ErrorLedger.h₀ c at h0
  have hD : D/α ≤ 3*ErrorLedger.h₁ := by
    by_cases hk : k.val < 2*c.K/3
    · simp only [D,gateDerivativeBound,if_pos hk,β,α,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (paperRate_buffer_ratio c k hk) (by norm_num)
    · simp only [D,gateDerivativeBound,if_neg hk,zero_div]
      unfold ErrorLedger.h₁
      positivity
  have eq1 : -(3*4 + D*4*c.S)/(c.S*α) = -12*(1/(c.S*α)) - 4*(D/α) := by
    field_simp [hα.ne',c.S_pos.ne']
    ring
  have eq2 : -(3*16 + D*16*c.S)/(c.S*(2*α)) = -24*(1/(c.S*α)) - 8*(D/α) := by
    field_simp [hα.ne',c.S_pos.ne']
    ring
  change -(3*4 + D*4*c.S)/(c.S*α) ≤ _ at h1
  change -(3*16 + D*16*c.S)/(c.S*(2*α)) ≤ _ at h2
  rw [eq1] at h1
  rw [eq2] at h2
  exact ⟨le_trans (by linarith only [h0,hD]) h1, le_trans (by linarith only [h0,hD]) h2⟩

end MatrixRun
end
end Feedback
