import Feedback.RawFubini
import Feedback.SourceMass
import Feedback.Failure

/-! Fubini for the source-payoff contribution to the column maximum in
Step 3, before the future gate is frozen. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback

/-- Reorder the complete multiscale kernel. The source h may be the product
of the realized slope and the column-payoff envelope. -/
theorem runKernel_freeze_reorder {K : ℕ} {S : ℝ} (hS : 0 < S)
    (a h : ℝ → ℝ) (g : Fin K → ℝ → ℝ) (α : Fin K → ℝ)
    (ha : Measurable a) (hh : Measurable h) (hg : ∀ k, Measurable (g k))
    (haR : ∀ t, a t ∈ Icc 0 4) (hgR : ∀ k t, g k t ∈ Icc 0 3)
    (hhR : ∀ t ∈ Icc 0 S, |h t| ≤ 4) (hα : ∀ k, 0 ≤ α k) :
    timeMean S (fun t => ∫ τ in Ioc 0 t, feedbackKernel a g α t τ * h τ) =
    (∑ k, timeMean S (fun τ => h τ * ∫ t in τ..S, impulse (α k) τ t * (a t * g k t))) / K := by
  let q (k : Fin K) (t : ℝ) := a t * g k t * expFilter (α k) 0 h t
  have hint (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ S) : IntervalIntegrable h volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top hh.aestronglyMeasurable 4
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with u hu
    exact hhR u ⟨hu.1.le,hu.2.trans h₁⟩
  have qint (k : Fin K) : IntervalIntegrable (q k) volume 0 S := by
    have hi : IntervalIntegrable (fun t => a t*g k t) volume 0 S := by
      apply intervalIntegrable_iff.mpr
      apply IntegrableOn.of_bound measure_Ioc_lt_top (ha.mul (hg k)).aestronglyMeasurable 12
      exact Filter.Eventually.of_forall fun t => by
        change |a t * g k t| ≤ 12
        rw [abs_of_nonneg (mul_nonneg (haR t).1 (hgR k t).1)]
        exact (mul_le_mul (haR t).2 (hgR k t).2 (hgR k t).1 (by norm_num)).trans (by norm_num)
    exact hi.mul_continuousOn (expFilter_regular (α := α k) (b := 0) (hint S hS.le le_rfl)).1.continuousOn
  have qeq (k : Fin K) (t : ℝ) (ht : 0 ≤ t) :
      q k t = a t*g k t * ∫ τ in Ioc 0 t, impulse (α k) τ t * h τ := by
    simp only [q, ← filterConvolution_eq_expFilter,filterConvolution,mul_zero,zero_add,
      intervalIntegral.integral_of_le ht]
  have swap (k : Fin K) : timeMean S (q k) =
      timeMean S (fun τ => h τ * ∫ t in τ..S, impulse (α k) τ t * (a t*g k t)) := by
    let F (t τ : ℝ) := (a t*g k t)*(impulse (α k) τ t * h τ)
    have hm : Measurable (Function.uncurry F) := by
      unfold F Function.uncurry impulse
      exact ((ha.mul (hg k)).comp measurable_fst).mul
        ((by fun_prop : Measurable (fun p : ℝ × ℝ => α k * Real.exp (-(α k)*(p.1-p.2)))).mul
        (hh.comp measurable_snd))
    have hb (t : ℝ) (ht : t ∈ Ioc 0 S) (u : ℝ) (hu : u ∈ Ioc 0 t) :
        |F t u| ≤ (4*3)*(α k*4) := by
      simp only [F,abs_mul,abs_of_nonneg (haR t).1,abs_of_nonneg (hgR k t).1]
      have hi : |impulse (α k) u t| ≤ α k := by
        unfold impulse
        rw [abs_of_nonneg (mul_nonneg (hα k) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (hα k) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα k)) (sub_nonneg.mpr hu.2)))
      exact mul_le_mul
        (mul_le_mul (haR t).2 (hgR k t).2 (hgR k t).1 (by norm_num))
        (mul_le_mul hi (hhR u ⟨hu.1.le,hu.2.trans ht.2⟩) (abs_nonneg _) (hα k))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    unfold timeMean
    simp only [intervalIntegral.integral_of_le hS.le]
    congr 1
    calc
      _ = ∫ t in Ioc 0 S, ∫ τ in Ioc 0 t, F t τ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [qeq k t ht.1.le, ← integral_const_mul]
      _ = ∫ τ in Ioc 0 S, ∫ t in Ioc τ S, F t τ :=
        causal_triangle_swap (by positivity [hα k]) F hm hb
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro τ hτ
        dsimp only
        rw [intervalIntegral.integral_of_le hτ.2, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by dsimp only [F]; ring
  calc
    _ = timeMean S (fun t => (∑ k, q k t)/K) := by
      unfold timeMean
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hS.le] at ht
      dsimp only
      rw [← intervalIntegral.integral_of_le ht.1,
        kernel_integral_against a g α ht.1 (hint t ht.1 ht.2)]
      simp_rw [qeq _ t ht.1, ← intervalIntegral.integral_of_le ht.1]
      simp_rw [mul_assoc (a t)]
      rw [← Finset.mul_sum]
      ring
    _ = (∑ k, timeMean S (q k))/K := by
      simp only [timeMean,intervalIntegral.integral_div,intervalIntegral.integral_finsetSum
        (fun k _ => qint k), ← Finset.sum_div]
      ring
    _ = _ := by simp_rw [swap]

end Feedback
