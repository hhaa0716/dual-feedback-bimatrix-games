import Feedback.Kernel

/-! Physical convolution of two exponential response kernels and the
scale-separated, finite-horizon estimates used in the row kernel. -/
open MeasureTheory Set
open scoped Interval
noncomputable section

namespace Feedback.Decoupling

def density (α u : ℝ) := α * Real.exp (-α*u)

def pair (α β u : ℝ) := ∫ v in (0:ℝ)..u, density α (u-v)*density β v

theorem continuous_density (α : ℝ) : Continuous (density α) := by
  unfold density
  fun_prop

theorem density_nonneg {α : ℝ} (hα : 0 ≤ α) (u : ℝ) : 0 ≤ density α u :=
  mul_nonneg hα (Real.exp_pos _).le

theorem density_integral (α S : ℝ) :
    (∫ u in (0:ℝ)..S, density α u) = 1 - Real.exp (-α*S) := by
  simpa only [density, impulse, sub_zero] using impulse_mass α 0 S

theorem pair_comm (α β u : ℝ) : pair α β u = pair β α u := by
  have h := intervalIntegral.integral_comp_sub_left
    (a := (0:ℝ)) (b := u) (fun v => density α v * density β (u-v)) u
  simpa [pair, mul_comm] using h

theorem pair_diagonal (α u : ℝ) :
    pair α α u = u*(α^2 * Real.exp (-α*u)) := by
  have h (v : ℝ) : density α (u-v)*density α v = α^2 * Real.exp (-α*u) := by
    unfold density
    rw [show -α*u = -α*(u-v)+ -α*v by ring, Real.exp_add]
    ring
  simp only [pair,h,intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem pair_explicit {α β : ℝ} (h : α ≠ β) (u : ℝ) :
    pair α β u = α*β/(α-β)*(Real.exp (-β*u)-Real.exp (-α*u)) := by
  let F (v : ℝ) := α*β/(α-β)*Real.exp (-α*(u-v)-β*v)
  have hd (v : ℝ) : HasDerivAt F (density α (u-v)*density β v) v := by
    have d := (((((hasDerivAt_id v).const_sub u).const_mul (-α)).sub
        ((hasDerivAt_id v).const_mul β)).exp).const_mul (α*β/(α-β))
    convert d using 1 <;> first | rfl | skip
    change (α * Real.exp (-α*(u-v)))*(β * Real.exp (-β*v)) =
      α*β/(α-β)*(Real.exp (-α*(u-v)-β*v)*(-α*(-1)-β*1))
    rw [show -α*(u-v)-β*v = -α*(u-v) + -β*v by ring, Real.exp_add]
    field_simp [sub_ne_zero.mpr h]
  have cont : Continuous (fun v => density α (u-v)*density β v) :=
    ((continuous_density α).comp (continuous_const.sub continuous_id)).mul (continuous_density β)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := u)
    (fun v _ => hd v) (cont.intervalIntegrable 0 u)
  change (∫ v in (0:ℝ)..u, _) = _
  rw [hi]
  simp [F, mul_sub]

theorem continuous_pair (α β : ℝ) : Continuous (pair α β) := by
  by_cases h : α = β
  · subst β
    simp_rw [show pair α α = fun u => u*(α^2*Real.exp (-α*u)) by funext u; exact pair_diagonal α u]
    fun_prop
  · rw [show pair α β = fun u => _ from funext (pair_explicit h)]
    fun_prop

theorem diagonal_integral {α S : ℝ} (hα : 0 < α) (hS : 0 ≤ S) :
    (∫ u in (0:ℝ)..S, |pair α α u|) ≤ 1 := by
  let F (u : ℝ) := -(1+α*u)*Real.exp (-α*u)
  have hd (u : ℝ) : HasDerivAt F (pair α α u) u := by
    have d := ((((hasDerivAt_id u).const_mul α).const_add 1).neg).mul
        (((hasDerivAt_id u).const_mul (-α)).exp)
    convert d using 1 <;> first | rfl | skip
    change pair α α u = -(α*1)*Real.exp (-α*u) + (-(1+α*u))*(Real.exp (-α*u)*(-α*1))
    rw [pair_diagonal]
    ring
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := S)
    (fun u _ => hd u) ((continuous_pair α α).intervalIntegrable 0 S)
  rw [intervalIntegral.integral_congr (g := pair α α) (fun u hu =>
    abs_of_nonneg (by rw [pair_diagonal]; have := (uIcc_of_le hS ▸ hu).1; positivity)), int]
  dsimp [F]
  simp only [mul_zero, add_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  have hn : 0 ≤ (1+α*S)*Real.exp (-α*S) := by positivity
  linarith

theorem pair_error_integral {α β S : ℝ} (hβ : 0 < β) (hβα : β < α) (hS : 0 ≤ S) :
    (∫ u in (0:ℝ)..S, |density β u - pair α β u|) ≤ 2*β/(α-β) := by
  have hc : 0 ≤ β/(α-β) := div_nonneg hβ.le (sub_nonneg.mpr hβα.le)
  have hv (u : ℝ) : |density β u - pair α β u| ≤
      β/(α-β)*(density β u + density α u) := by
    rw [show density β u - pair α β u = β/(α-β)*(density α u-density β u) by
      rw [pair_explicit (ne_of_gt hβα)]; unfold density; field_simp [(sub_pos.mpr hβα).ne']; ring,
      abs_mul,abs_of_nonneg hc]
    apply mul_le_mul_of_nonneg_left _ hc
    exact abs_le.mpr ⟨by linarith [density_nonneg hβ.le u, density_nonneg (hβ.trans hβα).le u],
      by linarith [density_nonneg hβ.le u, density_nonneg (hβ.trans hβα).le u]⟩
  calc
    _ ≤ ∫ u in (0:ℝ)..S, β/(α-β)*(density β u + density α u) := by
      apply intervalIntegral.integral_mono hS
        (((continuous_density β).sub (continuous_pair α β)).abs.intervalIntegrable _ _)
        ((continuous_const.mul ((continuous_density β).add (continuous_density α))).intervalIntegrable _ _)
        hv
    _ = β/(α-β)*((1-Real.exp (-β*S))+(1-Real.exp (-α*S))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((continuous_density β).intervalIntegrable _ _) ((continuous_density α).intervalIntegrable _ _),
        density_integral, density_integral]
    _ ≤ β/(α-β)*2 := mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-β*S),Real.exp_pos (-α*S)]) hc
    _ = _ := by ring

theorem scale_pair_error {i j : ℕ} (hij : i < j) {S : ℝ} (hS : 0 ≤ S) :
    (∫ u in (0:ℝ)..S, |density ((1/64:ℝ)^j) u - pair ((1/64:ℝ)^i) ((1/64:ℝ)^j) u|) ≤
      4*(1/64:ℝ)^(j-i) := by
  let r : ℝ := 1/64
  have h0 : 0 < r := by norm_num [r]
  have h1 : r < 1 := by norm_num [r]
  have hp : r^j < r^i := pow_lt_pow_right_of_lt_one₀ h0 h1 hij
  have hratio : r^j = r^i*r^(j-i) := by rw [← pow_add, Nat.add_sub_of_le hij.le]
  have hsmall : r^(j-i) ≤ 1/2 := calc
    _ ≤ r^1 := pow_le_pow_of_le_one h0.le h1.le (by omega)
    _ ≤ _ := by norm_num [r]
  refine (pair_error_integral (pow_pos h0 _) hp hS).trans ?_
  apply (div_le_iff₀ (sub_pos.mpr hp)).mpr
  rw [hratio]
  have := mul_nonneg (mul_nonneg (pow_pos h0 i).le (pow_pos h0 (j-i)).le)
    (show 0 ≤ 2-4*r^(j-i) by linarith)
  change 2 * (r^i * r^(j-i)) ≤ 4*r^(j-i)*(r^i - r^i*r^(j-i))
  nlinarith only [this]

/-- The cross tail charged when two causal paths are cut at their common
observation time, evaluated before averaging over their rates. -/
theorem cross_tail_integral {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (S : ℝ) :
    (∫ u in (0:ℝ)..S, density β u * Real.exp (-α*u)) ≤ β/(α+β) := by
  have hp : 0 < α+β := add_pos_of_nonneg_of_pos hα hβ
  have he (u : ℝ) : density β u * Real.exp (-α*u) = (β/(α+β))*density (α+β) u := by
    unfold density
    rw [show -(α+β)*u = -β*u + -α*u by ring, Real.exp_add]
    field_simp [hp.ne']
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, density_integral]
  exact mul_le_of_le_one_right (div_nonneg hβ.le hp.le) (by linarith [Real.exp_pos (-(α+β)*S)])

/-- The first moment controls a Lipschitz displacement across any real-time cell. -/
theorem density_first_moment {α S : ℝ} (hα : 0 < α) (hS : 0 ≤ S) :
    (∫ u in (0:ℝ)..S, density α u*u) ≤ 1/α := by
  have hd := diagonal_integral hα hS
  have hn (u : ℝ) (hu : u ∈ [[(0:ℝ),S]]) :
      |pair α α u| = α*(density α u*u) := by
    have hu0 : 0 ≤ u := (uIcc_of_le hS ▸ hu).1
    rw [pair_diagonal, abs_of_nonneg (by positivity)]
    unfold density
    ring
  rw [intervalIntegral.integral_congr hn, intervalIntegral.integral_const_mul] at hd
  exact (le_div_iff₀ hα).mpr (by linarith only [hd])

end Feedback.Decoupling
