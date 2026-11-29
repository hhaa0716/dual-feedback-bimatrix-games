import Feedback.SourceMass

/-! Pointwise cancellations in the column kernel of the Volterra reduction.
Both directions use the physical exponential response to the same forcing.
Propagating the bounded value of the *entire* forward filter at the source
time controls the forgotten history, including its initial component. -/
open MeasureTheory Set
open scoped Interval

namespace Feedback.DecouplingColumn
noncomputable section

/-- The two-response integral I_{k,r}(s,v), with α the observation rate. -/
def cross (α β : ℝ) (a : ℝ → ℝ) (s v : ℝ) : ℝ :=
  ∫ τ in v..s, (impulse α τ s * a τ) * impulse β v τ

/-- Future-directed filter with zero terminal value. This is definitionally
the same integral as the future filter used for forward/backward tracking. -/
def future (β S : ℝ) (a : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ τ in v..S, impulse β v τ * a τ

private theorem nonneg_imp {α : ℝ} (hα : 0 ≤ α) (v s : ℝ) : 0 ≤ impulse α v s :=
  mul_nonneg hα (Real.exp_pos _).le

private theorem int_input {a : ℝ → ℝ} (ha : Measurable a) (hr : ∀ t, a t ∈ Icc 0 4)
    (u v : ℝ) : IntervalIntegrable a volume u v := by
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound measure_Ioc_lt_top ha.aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hr x).1] using (hr x).2)

private theorem past_cont (α s : ℝ) : Continuous (fun τ => impulse α τ s) := by
  unfold impulse
  fun_prop

private theorem future_cont (β v : ℝ) : Continuous (impulse β v) := by
  unfold impulse
  fun_prop

private theorem source_mass (α t : ℝ) :
    (∫ τ in (0:ℝ)..t, impulse α τ t) = 1-Real.exp (-α*t) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t) (impulse α 0) t
  simp only [sub_self, sub_zero] at h
  simpa only [impulse, sub_zero] using h.trans (impulse_mass α 0 t)

theorem forward_le_four {α μ t : ℝ} (hα : 0 ≤ α) (hμ : μ ≤ 4) (ht : 0 ≤ t)
    {a : ℝ → ℝ} (ha : Measurable a) (hr : ∀ u, a u ∈ Icc 0 4) :
    filterConvolution α μ a t ≤ 4 := by
  have hi := (int_input ha hr 0 t).continuousOn_mul (past_cont α t).continuousOn
  have hle := intervalIntegral.integral_mono_on ht hi (((past_cont α t).intervalIntegrable 0 t).mul_const 4)
    (fun τ _ => mul_le_mul_of_nonneg_left (hr τ).2 (nonneg_imp hα τ t))
  change (∫ τ in (0:ℝ)..t, impulse α τ t * a τ) ≤ (∫ τ in (0:ℝ)..t, impulse α τ t * 4) at hle
  rw [intervalIntegral.integral_mul_const, source_mass] at hle
  unfold filterConvolution
  linarith only [hle, mul_le_mul_of_nonneg_left hμ (Real.exp_pos (-α*t)).le]

theorem future_le_four {β S v : ℝ} (hβ : 0 ≤ β) (hvS : v ≤ S)
    {a : ℝ → ℝ} (ha : Measurable a) (hr : ∀ u, a u ∈ Icc 0 4) :
    future β S a v ≤ 4 := by
  have hi := (int_input ha hr v S).continuousOn_mul (future_cont β v).continuousOn
  have hle := intervalIntegral.integral_mono_on hvS hi (((future_cont β v).intervalIntegrable v S).mul_const 4)
    (fun τ _ => mul_le_mul_of_nonneg_left (hr τ).2 (nonneg_imp hβ v τ))
  change future β S a v ≤ (∫ τ in v..S, impulse β v τ * 4) at hle
  rw [intervalIntegral.integral_mul_const, impulse_mass] at hle
  linarith only [hle, Real.exp_pos (-β*(S-v))]

theorem forward_propagate (α μ s v : ℝ)
    {a : ℝ → ℝ} (ha : Measurable a) (hr : ∀ u, a u ∈ Icc 0 4) :
    filterConvolution α μ a s = Real.exp (-α*(s-v))*filterConvolution α μ a v +
      ∫ τ in v..s, impulse α τ s * a τ := by
  have hhead : (∫ τ in (0:ℝ)..v, impulse α τ s * a τ) =
      Real.exp (-α*(s-v)) * ∫ τ in (0:ℝ)..v, impulse α τ v * a τ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [impulse]
    rw [show -α*(s-τ) = -α*(s-v)+(-α*(v-τ)) by ring, Real.exp_add]
    ring
  unfold filterConvolution
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((int_input ha hr 0 v).continuousOn_mul (past_cont α s).continuousOn)
    ((int_input ha hr v s).continuousOn_mul (past_cont α s).continuousOn),
    hhead, show -α*s = -α*(s-v)+(-α*v) by ring, Real.exp_add]
  ring

theorem future_propagate (β S s v : ℝ)
    {a : ℝ → ℝ} (ha : Measurable a) (hr : ∀ u, a u ∈ Icc 0 4) :
    future β S a v = (∫ τ in v..s, impulse β v τ * a τ) +
      Real.exp (-β*(s-v))*future β S a s := by
  have htail : (∫ τ in s..S, impulse β v τ * a τ) =
      Real.exp (-β*(s-v)) * ∫ τ in s..S, impulse β s τ * a τ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [impulse]
    rw [show -β*(τ-v) = -β*(s-v)+(-β*(τ-s)) by ring, Real.exp_add]
    ring
  unfold future
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((int_input ha hr v s).continuousOn_mul (future_cont β v).continuousOn)
    ((int_input ha hr s S).continuousOn_mul (future_cont β v).continuousOn), htail]

theorem cross_nonneg {α β s v : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hvs : v ≤ s)
    {a : ℝ → ℝ} (hr : ∀ u, 0 ≤ a u) : 0 ≤ cross α β a s v :=
  intervalIntegral.integral_nonneg hvs fun τ _ =>
    mul_nonneg (mul_nonneg (nonneg_imp hα τ s) (hr τ)) (nonneg_imp hβ v τ)

/-- Used for k<r. The whole past filter A_k(v) is at most four, so this
estimate absorbs its initial exponential tail as well. -/
theorem cross_forward_lower {α β μ s v : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hμ : μ ≤ 4) (hv : 0 ≤ v) (hvs : v ≤ s)
    {a : ℝ → ℝ} (ha : Measurable a) (hr : ∀ u, a u ∈ Icc 0 4) :
    impulse β v s * (filterConvolution α μ a s - 4*Real.exp (-α*(s-v))) ≤ cross α β a s v := by
  have hp := forward_propagate α μ s v ha hr
  have hA := forward_le_four hα hμ hv ha hr
  have hc : filterConvolution α μ a s - 4*Real.exp (-α*(s-v)) ≤
      ∫ τ in v..s, impulse α τ s * a τ := by
    linarith only [hp, mul_le_mul_of_nonneg_left hA (Real.exp_pos (-α*(s-v))).le]
  refine (mul_le_mul_of_nonneg_left hc (nonneg_imp hβ v s)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have hi := (int_input ha hr v s).continuousOn_mul (past_cont α s).continuousOn
  apply intervalIntegral.integral_mono_on hvs (hi.const_mul _) (hi.mul_continuousOn (future_cont β v).continuousOn)
  intro τ hτ
  rw [mul_comm (impulse β v s)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nonneg_imp hα τ s) (hr τ).1)
  apply mul_le_mul_of_nonneg_left _ hβ
  exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hβ (sub_nonneg.mpr hτ.2)])

/-- Used for k>r. The unobserved future filter B_r(s) is at most four. -/
theorem cross_backward_lower {α β S s v : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hvs : v ≤ s) (hsS : s ≤ S)
    {a : ℝ → ℝ} (ha : Measurable a) (hr : ∀ u, a u ∈ Icc 0 4) :
    impulse α v s * (future β S a v - 4*Real.exp (-β*(s-v))) ≤ cross α β a s v := by
  have hp := future_propagate β S s v ha hr
  have hB := future_le_four hβ hsS ha hr
  have hc : future β S a v - 4*Real.exp (-β*(s-v)) ≤ ∫ τ in v..s, impulse β v τ * a τ := by
    linarith only [hp, mul_le_mul_of_nonneg_left hB (Real.exp_pos (-β*(s-v))).le]
  refine (mul_le_mul_of_nonneg_left hc (nonneg_imp hα v s)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have hi := (int_input ha hr v s).continuousOn_mul (future_cont β v).continuousOn
  have hi' := (int_input ha hr v s).continuousOn_mul (past_cont α s).continuousOn
  apply intervalIntegral.integral_mono_on hvs (hi.const_mul _) (hi'.mul_continuousOn (future_cont β v).continuousOn)
  intro τ hτ
  have hm : impulse α v s ≤ impulse α τ s := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hα (sub_nonneg.mpr hτ.1)])) hα
  have hh := mul_le_mul_of_nonneg_right hm (mul_nonneg (nonneg_imp hβ v τ) (hr τ).1)
  linarith only [hh]

end
end Feedback.DecouplingColumn
