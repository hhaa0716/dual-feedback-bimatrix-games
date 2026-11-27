import Feedback.Clocks
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The Volterra kernel has total future mass at most 12 for each source time.
The strict triangle used below may omit the diagonal, which is null in every
one-dimensional Lebesgue integral. -/
open MeasureTheory Set
open scoped Interval

namespace Feedback

/-- The exponential response of a branch of rate α to a unit impulse at τ. -/
noncomputable def impulse (α τ t : ℝ) : ℝ := α * Real.exp (-α * (t - τ))

private theorem impulse_cont (α τ : ℝ) : Continuous (impulse α τ) := by
  unfold impulse
  fun_prop

theorem impulse_mass (α τ S : ℝ) :
    (∫ t in τ..S, impulse α τ t) = 1 - Real.exp (-α * (S-τ)) := by
  let F : ℝ → ℝ := fun t => -Real.exp (-α * (t-τ))
  have hF (t : ℝ) : HasDerivAt F (impulse α τ t) t := by
    have h := ((((hasDerivAt_id t).sub_const τ).const_mul (-α)).exp).neg
    convert h using 1 <;> first | rfl | (simp only [impulse, id_eq]; ring)
  simpa [F, sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF t) ((impulse_cont α τ).intervalIntegrable τ S)

/-- Paper kernel on its causal domain, extended by zero off the open triangle. -/
noncomputable def feedbackKernel {K : ℕ} (a : ℝ → ℝ) (g : Fin K → ℝ → ℝ)
    (α : Fin K → ℝ) (t τ : ℝ) : ℝ :=
  if τ < t then a t / K * ∑ k, g k t * impulse (α k) τ t else 0

private theorem majorant {K : ℕ} {a : ℝ → ℝ} {g : Fin K → ℝ → ℝ} {α : Fin K → ℝ}
    (ha : ∀ t, a t ∈ Icc 0 4) (hg : ∀ k t, g k t ∈ Icc 0 3)
    (hα : ∀ k, 0 ≤ α k) (t τ : ℝ) :
    0 ≤ feedbackKernel a g α t τ ∧
    feedbackKernel a g α t τ ≤ (12/(K:ℝ)) * ∑ k, impulse (α k) τ t := by
  have hi (k : Fin K) : 0 ≤ impulse (α k) τ t :=
    mul_nonneg (hα k) (Real.exp_pos _).le
  have hsum : (∑ k, g k t * impulse (α k) τ t) ≤ 3 * ∑ k, impulse (α k) τ t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hg k t).2 (hi k)
  unfold feedbackKernel
  split_ifs
  · have hn := Finset.sum_nonneg (s := Finset.univ) fun k _ => mul_nonneg (hg k t).1 (hi k)
    refine ⟨mul_nonneg (div_nonneg (ha t).1 (by positivity)) hn, ?_⟩
    calc
      _ ≤ (4 / (K:ℝ)) * (3 * ∑ k, impulse (α k) τ t) :=
        mul_le_mul (div_le_div_of_nonneg_right (ha t).2 (by positivity)) hsum hn (by positivity)
      _ = _ := by ring
  · exact ⟨le_rfl, mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hi k)⟩

private theorem bounded_kernel {K : ℕ} {a : ℝ → ℝ} {g : Fin K → ℝ → ℝ} {α : Fin K → ℝ}
    (ha : ∀ t, a t ∈ Icc 0 4) (hg : ∀ k t, g k t ∈ Icc 0 3)
    (hα : ∀ k, 0 ≤ α k) (t τ : ℝ) :
    ‖feedbackKernel a g α t τ‖ ≤ (12/(K:ℝ)) * ∑ k, α k := by
  rw [Real.norm_eq_abs, abs_of_nonneg (majorant ha hg hα t τ).1]
  by_cases h : τ < t
  · refine (majorant ha hg hα t τ).2.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => ?_) (by positivity))
    unfold impulse
    apply mul_le_of_le_one_right (hα k)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα k)) (sub_nonneg.mpr h.le))
  · rw [feedbackKernel, if_neg h]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hα k)

theorem kernel_source_mass {K : ℕ} (hK : 0 < K) {a : ℝ → ℝ}
    {g : Fin K → ℝ → ℝ} {α : Fin K → ℝ}
    (ha : ∀ t, a t ∈ Icc 0 4) (hg : ∀ k t, g k t ∈ Icc 0 3)
    (hα : ∀ k, 0 ≤ α k) {τ S : ℝ} (hτ : 0 ≤ τ) (hS : τ ≤ S) :
    (∫ t in Ioc 0 S, feedbackKernel a g α t τ) ≤ 12 := by
  have heq : (fun t => feedbackKernel a g α t τ) =
      (Ioi τ).indicator (fun t => a t / K * ∑ k, g k t * impulse (α k) τ t) := by
    funext t
    simp only [feedbackKernel, Set.indicator_apply, Set.mem_Ioi]
  rw [heq, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hτ]
  have hi : Continuous (fun t => (12/(K:ℝ)) * ∑ k, impulse (α k) τ t) := by
    dsimp [impulse]
    fun_prop
  calc
    _ ≤ ∫ t in Ioc τ S, (12/(K:ℝ)) * ∑ k, impulse (α k) τ t := by
      apply integral_mono_of_nonneg _ (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self) _
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc τ S) measurableSet_Ioc] with t ht
        simpa [feedbackKernel, if_pos ht.1] using (majorant ha hg hα t τ).1
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc τ S) measurableSet_Ioc] with t ht
        simpa [feedbackKernel, if_pos ht.1] using (majorant ha hg hα t τ).2
    _ = (12/(K:ℝ)) * ∑ k, (1 - Real.exp (-α k * (S-τ))) := by
      rw [← intervalIntegral.integral_of_le hS, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun i _ => (impulse_cont (α i) τ).intervalIntegrable τ S)]
      simp_rw [impulse_mass]
    _ ≤ (12/(K:ℝ)) * ∑ _k : Fin K, (1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun k _ => sub_le_self _ (Real.exp_pos _).le
    _ = 12 := by simp [ne_of_gt hK]

/-- Average over all observation times and all source times in the initial window.
The proof obtains joint integrability from bounded measurable gates, then swaps integrals. -/
theorem kernel_preheat_average {K : ℕ} (hK : 0 < K) {a : ℝ → ℝ}
    {g : Fin K → ℝ → ℝ} {α : Fin K → ℝ}
    (haM : Measurable a) (hgM : ∀ k, Measurable (g k))
    (ha : ∀ t, a t ∈ Icc 0 4) (hg : ∀ k t, g k t ∈ Icc 0 3)
    (hα : ∀ k, 0 ≤ α k) {S U : ℝ} (hS : 0 < S) (hU : 0 ≤ U) (hUS : U ≤ S) :
    (∫ t in Ioc 0 S, ∫ τ in Ioc 0 U, feedbackKernel a g α t τ) / S ≤ 12*U/S := by
  have hm : Measurable (Function.uncurry (feedbackKernel a g α)) := by
    unfold Function.uncurry feedbackKernel impulse
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) _ measurable_const
    exact ((haM.comp measurable_fst).div_const _).mul (Finset.measurable_sum _ fun k _ =>
      ((hgM k).comp measurable_fst).mul (by fun_prop))
  have hint : Integrable (Function.uncurry (feedbackKernel a g α))
      ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 U))) := by
    apply Integrable.of_bound hm.aestronglyMeasurable ((12/(K:ℝ)) * ∑ k, α k)
    exact Filter.Eventually.of_forall fun x => bounded_kernel ha hg hα x.1 x.2
  rw [integral_integral_swap hint]
  apply div_le_div_of_nonneg_right _ hS.le
  calc
    _ ≤ ∫ _ : ℝ in Ioc 0 U, (12:ℝ) := by
      apply setIntegral_mono_on hint.integral_prod_right (by simp) measurableSet_Ioc
      exact fun τ hτ => kernel_source_mass hK ha hg hα hτ.1.le (hτ.2.trans hUS)
    _ = 12 * U := by rw [setIntegral_const, Real.volume_real_Ioc]; simp [max_eq_left hU, mul_comm]


/-- The actual integrated extra clipping penalty in Appendix C.1, with U=hP_H
and the concrete 64-ary short or long schedule. All horizon and preheat
estimates follow from the clock definitions. -/
theorem paper_schedule_preheat (c : Clock)
    {a : ℝ → ℝ} {g : Fin c.K → ℝ → ℝ} {α : Fin c.K → ℝ}
    (haM : Measurable a) (hgM : ∀ k, Measurable (g k))
    (ha : ∀ t, a t ∈ Icc 0 4) (hg : ∀ k t, g k t ∈ Icc 0 3) (hα : ∀ k, 0 ≤ α k)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/5) :
    ((7/4)/(2-s/(1-s))) * (1-s) * (3/20) *
      ((∫ t in Ioc 0 c.S, ∫ τ in Ioc 0 (c.h*(window c.h (c.H-1):ℝ)),
          feedbackKernel a g α t τ) / c.S) < (1:ℝ)/10^20 := by
  let P : ℝ := window c.h (c.H-1)
  have hT := (Nat.cast_pos (α := ℝ)).mpr c.T_pos
  have hstep : c.h * (c.T:ℝ) = c.S := by
    unfold Clock.h
    exact div_mul_cancel₀ _ hT.ne'
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hPT : P ≤ (c.T:ℝ) := Nat.cast_le.mpr c.warm_within_horizon.le
  have hUS : c.h*P ≤ c.S := (mul_le_mul_of_nonneg_left hPT c.h_pos.le).trans hstep.le
  have hh := kernel_preheat_average c.K_pos haM hgM ha hg hα c.S_pos
    (mul_nonneg c.h_pos.le hP) hUS
  have hden : 0 < 1-s := by linarith
  have hq : s/(1-s) ≤ 1/4 := (div_le_iff₀ hden).mpr (by linarith)
  have hd : 0 < 2-s/(1-s) := by linarith
  let coeff := ((7/4)/(2-s/(1-s))) * (1-s) * (3/20)
  have hc : 0 ≤ coeff := by dsimp [coeff]; positivity
  change coeff * _ < _
  calc
    _ ≤ coeff * (12*(c.h*P)/c.S) := mul_le_mul_of_nonneg_left hh hc
    _ = 12 * ((7/4)/(2-s/(1-s))) * (1-s) * (3/20) * P / (c.T:ℝ) := by
      have hw : 12*(c.h*P)/c.S = 12*P/(c.T:ℝ) := by
        apply (div_eq_div_iff c.S_pos.ne' hT.ne').2
        rw [← hstep]; ring
      rw [hw]; dsimp [coeff]; ring
    _ < _ := c.warm_penalty hs hs'

end Feedback
