import Feedback.Realized
import Feedback.SourceMass

/-! Physical rates, initialization and temporal moments for the clipped slope
on a failed paper trajectory. Scale indices in this file start at zero. -/
open MeasureTheory Set
open scoped Interval BigOperators

namespace Feedback
noncomputable section

def paperRate (k : ℕ) : ℝ := (1/64:ℝ)^k

def paperBuffer (c : Clock) : ℕ := 2*c.K/3+20-1

theorem paperRate_pos (k : ℕ) : 0 < paperRate k := by
  unfold paperRate
  positivity

theorem paperBuffer_lt (c : Clock) : paperBuffer c < c.K := by
  have := c.K_large
  unfold paperBuffer
  omega

theorem paperRate_boundary (c : Clock) (k : Fin c.K) :
    1/(c.S*paperRate k.val) ≤ ErrorLedger.h₀ c := by
  have hk : k.val ≤ c.K-1 := by omega
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) hk
  have hcs : 0 < c.timeScale := lt_of_lt_of_le (by norm_num) c.scale_lower
  apply one_div_le_one_div_of_le hcs
  unfold Clock.S paperRate
  rw [one_div_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℝ) < 64^k.val)]
  exact mul_le_mul_of_nonneg_left hp hcs.le

theorem paperRate_buffer_ratio (c : Clock) (k : Fin c.K)
    (hk : k.val < 2*c.K/3) :
    paperRate (paperBuffer c)/paperRate k.val ≤ ErrorLedger.h₁ := by
  have he : k.val+20 ≤ paperBuffer c := by unfold paperBuffer; omega
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) he
  rw [pow_add] at hp
  unfold paperRate ErrorLedger.h₁
  rw [one_div_pow, one_div_pow]
  field_simp
  linarith only [hp]

namespace MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem heldSlope_intervalIntegrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (l r : ℝ) :
    IntervalIntegrable (heldSlope c z) volume l r := by
  apply intervalIntegrable_iff.mpr
  exact IntegrableOn.of_bound measure_Ioc_lt_top (heldSlope_measurable c z).aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun t => by
      obtain ⟨h0,h4⟩ := heldSlope_range c z hs hs' t
      simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h4)

theorem heldSlope_mean_range (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    timeMean c.S (heldSlope c z) ∈ Icc (1/4) 4 := by
  have hi := heldSlope_intervalIntegrable c z hs hs' 0 c.S
  have lo := intervalIntegral.integral_mono_on c.S_pos.le
    (f := fun _ => (1/4:ℝ)) intervalIntegrable_const hi
    (fun t _ => (clipSlope_mem (c := z.rawSlope (min ⌊t/c.h⌋₊ (c.T-1))) hs hs').1)
  have up := intervalIntegral.integral_mono_on c.S_pos.le hi
    (g := fun _ => (4:ℝ)) intervalIntegrable_const
    (fun t _ => (heldSlope_range c z hs hs' t).2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at lo up
  exact ⟨(le_div_iff₀ c.S_pos).mpr (by linarith), (div_le_iff₀ c.S_pos).mpr (by linarith)⟩

/-- The paper initializes every clipped-slope filter with the mean over the entire run. -/
def paperBranch (k : ℕ) :=
  expFilter (paperRate k) (timeMean c.S (heldSlope c z)) (heldSlope c z)

theorem paperBranch_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ) :
    Continuous (paperBranch c z k) := by
  let q := fun v : ℝ => (paperRate k * Real.exp (paperRate k * v)) * heldSlope c z v
  have hi (l r : ℝ) : IntervalIntegrable q volume l r :=
    (heldSlope_intervalIntegrable c z hs hs' l r).continuousOn_mul (by fun_prop)
  have hc := intervalIntegral.continuous_primitive hi 0
  exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-paperRate k * t))).mul
    (continuous_const.add hc)

theorem paperBranch_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ) :
    AbsolutelyContinuousOnInterval (paperBranch c z k) 0 c.S ∧
    AEFollows (heldSlope c z) (paperBranch c z k) (paperRate k) 0 c.S :=
  expFilter_regular (heldSlope_intervalIntegrable c z hs hs' 0 c.S)

theorem paperBranch_range (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : paperBranch c z k t ∈ Icc (1/4) 4 := by
  let α := paperRate k
  let a := heldSlope c z
  let b := timeMean c.S a
  have hb := heldSlope_mean_range c z hs hs'
  change b ∈ Icc (1/4) 4 at hb
  have ha (τ : ℝ) : a τ ∈ Icc (1/4) 4 :=
    ⟨(clipSlope_mem (c := z.rawSlope (min ⌊τ/c.h⌋₊ (c.T-1))) hs hs').1,
      (heldSlope_range c z hs hs' τ).2⟩
  have hc : Continuous (fun τ => impulse α τ t) := by unfold impulse; fun_prop
  have hcI : IntervalIntegrable (fun τ => impulse α τ t) volume 0 t := hc.intervalIntegrable 0 t
  have hm := (heldSlope_intervalIntegrable c z hs hs' 0 t).continuousOn_mul hc.continuousOn
  have hkernel (τ : ℝ) : 0 ≤ impulse α τ t := mul_nonneg (paperRate_pos k).le (Real.exp_pos _).le
  have hlo := intervalIntegral.integral_mono_on ht (hcI.mul_const (1/4:ℝ)) hm
    (fun τ _ => mul_le_mul_of_nonneg_left (ha τ).1 (hkernel τ))
  have hup := intervalIntegral.integral_mono_on ht hm (hcI.mul_const (4:ℝ))
    (fun τ _ => mul_le_mul_of_nonneg_left (ha τ).2 (hkernel τ))
  have rev := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t) (impulse α 0) t
  simp only [sub_self, sub_zero] at rev
  have mass : (∫ τ in (0:ℝ)..t, impulse α τ t) = 1-Real.exp (-α*t) := by
    simpa only [impulse, sub_zero] using rev.trans (impulse_mass α 0 t)
  change (∫ τ in (0:ℝ)..t, impulse α τ t * (1/4)) ≤ (∫ τ in (0:ℝ)..t, impulse α τ t * a τ) at hlo
  change (∫ τ in (0:ℝ)..t, impulse α τ t * a τ) ≤ (∫ τ in (0:ℝ)..t, impulse α τ t * 4) at hup
  rw [intervalIntegral.integral_mul_const, mass] at hlo hup
  change expFilter α b a t ∈ Icc (1/4) 4
  rw [← filterConvolution_eq_expFilter, filterConvolution]
  exact ⟨by linarith only [hlo, mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos (-α*t)).le],
    by linarith only [hup, mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos (-α*t)).le]⟩

theorem paperBranch_deriv_bound (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : ℕ) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 c.S → |deriv (paperBranch c z k) t| ≤ 4*paperRate k := by
  filter_upwards [(paperBranch_regular c z hs hs' k).2] with t he ht
  rw [he ht, abs_mul, abs_of_pos (paperRate_pos k), mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (paperRate_pos k).le
  have h1 := paperBranch_range c z hs hs' k ((uIcc_of_le c.S_pos.le ▸ ht).1)
  have h2 := heldSlope_range c z hs hs' t
  exact abs_le.mpr ⟨by linarith [h1.2,h2.1], by linarith [h1.1,h2.2]⟩

end MatrixRun
end
end Feedback
