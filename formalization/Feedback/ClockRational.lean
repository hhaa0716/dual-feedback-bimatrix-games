import Feedback.Clocks

/-! Natural numerators and a common denominator for the physical update rates.
The time horizon already contains the slowest branch period, so multiplying
the reciprocal scale into the horizon leaves an integer on every branch. -/

namespace Feedback.ClockRational

def scaleNat : Clock → ℕ
  | .short => 2^30
  | .long => 2^36

def invMuNat : Clock → ℕ
  | .short => 2^24
  | .long => 2^30

theorem scaleNat_cast (c : Clock) : (scaleNat c : ℝ) = c.timeScale := by
  cases c <;> norm_num [scaleNat, Clock.timeScale]

theorem invMuNat_cast (c : Clock) : (invMuNat c : ℝ) = c.mu⁻¹ := by
  cases c <;> norm_num [invMuNat, Clock.mu]

/-- The natural expression for the iteration count contains no real ceil. -/
def stepCount (c : Clock) : ℕ :=
  40 * (scaleNat c * 64^(c.K-1)) * invMuNat c + 1

theorem stepCount_eq (c : Clock) : stepCount c = c.T := by
  have he : 40*c.S/c.mu =
      ((40*(scaleNat c * 64^(c.K-1))*invMuNat c : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, scaleNat_cast,
      invMuNat_cast, div_eq_mul_inv, Clock.S]
  simp only [stepCount, Clock.T, he, Nat.ceil_natCast]

/-- Each branch count is rounded on this integer grid. -/
def gridDen (c : Clock) (m : ℕ) : ℕ := 100*m*stepCount c*invMuNat c

theorem gridDen_eq (c : Clock) (m : ℕ) : gridDen c m = c.D m := by
  have he : 100*(m:ℝ)*c.T/c.mu =
      ((100*m*stepCount c*invMuNat c : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, stepCount_eq, invMuNat_cast, div_eq_mul_inv]
  simp only [gridDen, Clock.D, he, Nat.ceil_natCast]

/-- The numerator of the branch rate on the common iteration grid. -/
def rateNum (c : Clock) (k : Fin c.K) : ℕ :=
  scaleNat c * 64^(c.K-1-k.val)

def ratRate (c : Clock) (k : Fin c.K) : ℚ :=
  (rateNum c k : ℚ) / stepCount c

theorem ratRate_cast (c : Clock) (k : Fin c.K) : (ratRate c k : ℝ) = rate c.h k.val := by
  have hk : k.val ≤ c.K-1 := by omega
  have hexp : (c.K-1-k.val)+k.val = c.K-1 := Nat.sub_add_cancel hk
  have he : (64:ℝ)^(c.K-1-k.val) * 64^k.val = 64^(c.K-1) := by
    rw [← pow_add, hexp]
  have hd : (c.T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.T_pos.ne'
  have hp : (64:ℝ)^k.val ≠ 0 := by positivity
  have hc : (ratRate c k : ℝ) = (rateNum c k : ℝ) / c.T := by
    simp only [ratRate, Rat.cast_div, Rat.cast_natCast, stepCount_eq]
  rw [hc]
  simp only [rateNum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, scaleNat_cast,
    rate, Clock.h, Clock.S, one_div_pow]
  field_simp
  linear_combination c.timeScale*he

theorem rateNum_le_T (c : Clock) (k : Fin c.K) : rateNum c k ≤ c.T := by
  have hr := rate_le_one c.h_pos c.h_le_one k.val
  rw [← ratRate_cast c k] at hr
  simp only [ratRate, Rat.cast_div, Rat.cast_natCast, stepCount_eq] at hr
  exact_mod_cast (div_le_one (Nat.cast_pos.mpr c.T_pos : (0:ℝ)<c.T)).mp hr

theorem rate_encoding (c : Clock) :
    0 < c.T ∧ ∀ k : Fin c.K, rateNum c k ≤ c.T ∧
      rate c.h k.val = (rateNum c k : ℝ) / c.T ∧
      ratRate c k = (rateNum c k : ℚ) / c.T := by
  refine ⟨c.T_pos, fun k => ⟨rateNum_le_T c k, ?_, ?_⟩⟩
  · rw [← ratRate_cast, ratRate, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, stepCount_eq]
  · rw [ratRate, stepCount_eq]

#print axioms rate_encoding

end Feedback.ClockRational


