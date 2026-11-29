import Feedback.Failure
import Feedback.Moments

/-! Absolute weighted filter defects, allowing signed potentials. -/
open MeasureTheory Set
open scoped Interval NNReal
noncomputable section
namespace Feedback.PotentialIntegration

/-- Integration by parts for a signed Lipschitz multiplier of an actual branch ODE. -/
theorem weighted_defect {a A g : ℝ → ℝ} {α S D M : ℝ}
    (hS : 0 < S) (hα : 0 < α) (hD : 0 ≤ D)
    (ha : AbsolutelyContinuousOnInterval A 0 S) (hode : AEFollows a A α 0 S)
    (hr : ∀ t ∈ uIcc 0 S, |A t| ≤ 4) (hg : ∀ t ∈ uIcc 0 S, |g t| ≤ M)
    (hl : ∀ x ∈ uIcc 0 S, ∀ y ∈ uIcc 0 S, dist (g x) (g y) ≤ D*dist x y) :
    |timeMean S (fun t => g t*(a t-A t))| ≤
      8*M*(1/(S*α)) + 4*(D/α) := by
  let d : ℝ≥0 := ⟨D,hD⟩
  have hlip : LipschitzOnWith d g (uIcc 0 S) := LipschitzOnWith.of_dist_le_mul hl
  have hid := first_filter_moment ha hlip.absolutelyContinuousOnInterval hode
  have hterm : |∫ t in (0:ℝ)..S, deriv g t*A t| ≤ (D*4)*S := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := (0:ℝ)) (b := S) (f := fun t => deriv g t*A t) (C := D*4) (by
        filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne S] with t h0 h1 hm
        have hm' := uIoc_subset_uIcc hm
        have hmem := uIcc_of_le hS.le ▸ hm'
        have hn : uIcc 0 S ∈ nhds t := by
          rw [uIcc_of_le hS.le]
          exact Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm h0)) (lt_of_le_of_ne hmem.2 h1)
        have dg := norm_deriv_le_of_lipschitzOn hn hlip
        rw [Real.norm_eq_abs] at dg
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul dg (hr t hm') (abs_nonneg _) hD)
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hS.le] using h
  have hb (t : ℝ) (ht : t ∈ uIcc 0 S) : |g t*A t| ≤ M*4 := by
    rw [abs_mul]
    exact mul_le_mul (hg t ht) (hr t ht) (abs_nonneg _) ((abs_nonneg _).trans (hg t ht))
  have hres : |α * (∫ t in (0:ℝ)..S, g t*(a t-A t))| ≤ 8*M + D*4*S := by
    rw [hid]
    calc
      _ ≤ |g S*A S - g 0*A 0| + |∫ t in (0:ℝ)..S, deriv g t*A t| := abs_sub _ _
      _ ≤ _ := by
        linarith only [abs_sub (g S*A S) (g 0*A 0), hb S right_mem_uIcc, hb 0 left_mem_uIcc, hterm]
  rw [abs_mul,abs_of_pos hα] at hres
  unfold timeMean
  rw [abs_div,abs_of_pos hS]
  apply (div_le_iff₀ hS).2
  calc
    _ ≤ (8*M+D*4*S)/α := (le_div_iff₀ hα).2 (by linarith only [hres])
    _ = _ := by field_simp

theorem defect_sub {S : ℝ} {g a A Z : ℝ → ℝ}
    (hiA : IntervalIntegrable (fun t => g t*(a t-A t)) volume 0 S)
    (hiZ : IntervalIntegrable (fun t => g t*(a t-Z t)) volume 0 S) :
    |timeMean S (fun t => g t*(A t-Z t))| ≤
      |timeMean S (fun t => g t*(a t-Z t))| + |timeMean S (fun t => g t*(a t-A t))| := by
  have he (t : ℝ) : g t*(A t-Z t) = g t*(a t-Z t) - g t*(a t-A t) := by ring
  unfold timeMean
  simp_rw [he]
  rw [intervalIntegral.integral_sub hiZ hiA,sub_div]
  exact abs_sub _ _

end Feedback.PotentialIntegration
