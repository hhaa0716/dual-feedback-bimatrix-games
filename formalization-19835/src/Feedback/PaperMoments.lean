import Feedback.PaperMomentFilter
import Feedback.PaperGate
import Feedback.PaperMomentSum

/-! The two source-mass inequalities in Appendix C.3, on the trajectory of
the finite matrix run, with the paper's gate, filter, initialization and rates. -/
open MeasureTheory Set
open scoped Interval BigOperators

namespace Feedback
noncomputable section
namespace MatrixRun

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def momentGate := paperGate c (paperBranch c z (paperBuffer c))

def paperFirstMoment (t : ℝ) : ℝ :=
  (∑ k, momentGate c z k t * paperBranch c z k.val t) / c.K

def paperSecondMoment (t : ℝ) : ℝ :=
  (∑ k, momentGate c z k t * paperBranch c z k.val t ^ 2) / c.K

def paperSourceMass (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, feedbackKernel (heldSlope c z) (momentGate c z) (fun k => paperRate k.val) t τ

def paperSourceSlopeMass (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, feedbackKernel (heldSlope c z) (momentGate c z) (fun k => paperRate k.val) t τ *
    heldSlope c z τ

theorem momentGate_measurable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K) :
    Measurable (momentGate c z k) :=
  paperGate_measurable c k (paperBranch_continuous c z hs hs' _).measurable

theorem momentGate_range (k : Fin c.K) (t : ℝ) : momentGate c z k t ∈ Icc 0 3 :=
  paperGate_range c _ k t

theorem momentGate_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K) :
    Continuous (momentGate c z k) := by
  unfold momentGate paperGate
  by_cases hk : k.val < 2*c.K/3
  · simp only [if_pos hk]
    exact continuous_const.mul (paperGateFactor_lipschitz.continuous.comp
      (paperBranch_continuous c z hs hs' _))
  · simp only [if_neg hk]
    exact continuous_const

theorem paperMoment_integrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    IntervalIntegrable (paperFirstMoment c z) volume 0 c.S ∧
    IntervalIntegrable (paperSecondMoment c z) volume 0 c.S := by
  have hi := filtered_moment_intervalIntegrable (b := timeMean c.S (heldSlope c z))
    (fun k : Fin c.K => paperRate k.val) (heldSlope_intervalIntegrable c z hs hs' 0 c.S)
    (momentGate_measurable c z hs hs') (momentGate_range c z)
  constructor
  · have h := hi 1
    simp only [pow_one] at h
    exact h
  · exact hi 2

theorem paper_filter_moment_bounds (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K) :
    timeMean c.S (fun t => momentGate c z k t * (heldSlope c z t - paperBranch c z k.val t))
        ≤ 12*(ErrorLedger.h₀ c + ErrorLedger.h₁) ∧
    timeMean c.S (fun t => momentGate c z k t *
        (heldSlope c z t * paperBranch c z k.val t - paperBranch c z k.val t ^ 2))
        ≤ 24*(ErrorLedger.h₀ c + ErrorLedger.h₁) := by
  let β := paperRate (paperBuffer c)
  let D := gateDerivativeBound c k β
  let α := paperRate k.val
  have hα : 0 < α := paperRate_pos _
  have hβ : 0 < β := paperRate_pos _
  have hr := paperBranch_regular c z hs hs' k.val
  have hb := (paperBranch_regular c z hs hs' (paperBuffer c)).1
  have hg := paperGate_ac c k hb
  have hd := paperGate_deriv_bound c k c.S_pos hβ.le hb (paperBranch_deriv_bound c z hs hs' _)
  have hm := filter_moment_error_bounds hα c.S_pos hr.1 hg hr.2
      (fun t ht => by
        have h := paperBranch_range c z hs hs' k.val ((uIcc_of_le c.S_pos.le ▸ ht).1)
        exact ⟨le_trans (by norm_num) h.1,h.2⟩)
      (fun t _ => momentGate_range c z k t) hd
  have h0 := paperRate_boundary c k
  have h1 : D/α ≤ 3*ErrorLedger.h₁ := by
    by_cases hk : k.val < 2*c.K/3
    · simp only [D, gateDerivativeBound, if_pos hk, α, β, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (paperRate_buffer_ratio c k hk) (by norm_num)
    · simp only [D, gateDerivativeBound, if_neg hk, zero_div]
      unfold ErrorLedger.h₁
      positivity
  have split (x y : ℝ) :
      (x + y*D*c.S)/(c.S*α) = x*(1/(c.S*α)) + y*(D/α) := by
    field_simp [c.S_pos.ne',hα.ne']
  change 1/(c.S*α) ≤ ErrorLedger.h₀ c at h0
  change _ ≤ (12 + 4*D*c.S)/(c.S*α) ∧ _ ≤ (24 + 8*D*c.S)/(c.S*α) at hm
  rw [split,split] at hm
  exact ⟨hm.1.trans (by linarith only [h0,h1]),hm.2.trans (by linarith only [h0,h1])⟩

/-- The complete source-time and observation-time estimate for a failed
matrix run, simultaneously for both source moments and for either schedule. -/
theorem paper_source_moment_bounds (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    timeMean c.S (paperSourceMass c z) ≤
      timeMean c.S (paperFirstMoment c z) + 12*(ErrorLedger.h₀ c + ErrorLedger.h₁) ∧
    timeMean c.S (paperSourceSlopeMass c z) ≤
      timeMean c.S (paperSecondMoment c z) + 24*(ErrorLedger.h₀ c + ErrorLedger.h₁) := by
  have h0 : 0 ≤ timeMean c.S (heldSlope c z) :=
    le_trans (by norm_num) (heldSlope_mean_range c z hs hs').1
  have h := source_time_mean_moments c.K_pos c.S_pos h0 (heldSlope_measurable c z)
    (momentGate_measurable c z hs hs') (heldSlope_range c z hs hs')
    (momentGate_range c z) (fun k => (paperRate_pos k.val).le)
    (fun k => (paper_filter_moment_bounds c z hs hs' k).1)
    (fun k => (paper_filter_moment_bounds c z hs hs' k).2)
  have set_eq (F : ℝ → ℝ → ℝ) :
      timeMean c.S (fun t => ∫ τ in Ioc 0 t, F t τ) =
      timeMean c.S (fun t => ∫ τ in (0:ℝ)..t, F t τ) := by
    unfold timeMean
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    exact (intervalIntegral.integral_of_le ((uIcc_of_le c.S_pos.le ▸ ht).1)).symm
  unfold paperSourceMass paperSourceSlopeMass
  rw [set_eq,set_eq]
  exact h

end MatrixRun
end
end Feedback
