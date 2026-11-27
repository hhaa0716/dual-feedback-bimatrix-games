import Feedback.Drift

/-!
# Instantiating the two finite schedules
The geometric factor in the time horizon is kept as a symbolic power.
The tail bounds use only ten of its factors.
-/
namespace Feedback

inductive Clock where
  | short
  | long
deriving DecidableEq

namespace Clock
noncomputable section

def K : Clock → ℕ
  | .short => 3 * 2^56
  | .long => 3 * 2^72

def timeScale : Clock → ℝ
  | .short => 2^30
  | .long => 2^36

def mu : Clock → ℝ
  | .short => 1/2^24
  | .long => 1/2^30

def S (c : Clock) : ℝ := c.timeScale * 64^(c.K-1)
def T (c : Clock) : ℕ := ⌈40*c.S/c.mu⌉₊ + 1
def h (c : Clock) : ℝ := c.S / c.T
def D (c : Clock) (m : ℕ) : ℕ := ⌈100*(m:ℝ)*c.T/c.mu⌉₊
def eps (c : Clock) (m : ℕ) : ℝ := m / (2*(c.D m:ℝ))
def beta (c : Clock) (m : ℕ) : ℝ := 1/(7*(c.K:ℝ)) + c.T*c.eps m
def H (c : Clock) : ℕ := 3*c.K/16

theorem K_large (c : Clock) : 65536 ≤ c.K := by cases c <;> norm_num [K]
theorem K_pos (c : Clock) : 0 < c.K := by have := c.K_large; omega
theorem K_dvd256 (c : Clock) : 256 ∣ c.K := by cases c <;> decide
theorem mu_pos (c : Clock) : 0 < c.mu := by cases c <;> norm_num [mu]
theorem mu_small (c : Clock) : c.mu ≤ 1/2^24 := by cases c <;> norm_num [mu]
theorem scale_lower (c : Clock) : 2^30 ≤ c.timeScale := by
  cases c <;> norm_num [timeScale]
theorem S_pos (c : Clock) : 0 < c.S := by
  have hscale : 0 < c.timeScale := lt_of_lt_of_le (by norm_num) c.scale_lower
  unfold S
  positivity
theorem T_pos (c : Clock) : 0 < c.T := Nat.succ_pos _
theorem h_pos (c : Clock) : 0 < c.h :=
  div_pos c.S_pos (Nat.cast_pos.mpr c.T_pos)
theorem h_le_one (c : Clock) : c.h ≤ 1 := by
  have hμ := c.mu_pos
  have hμ40 : c.mu ≤ 40 := c.mu_small.trans (by norm_num)
  have hS : c.S ≤ 40*c.S/c.mu := (le_div_iff₀ hμ).mpr (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hμ40 c.S_pos.le)
  have hh := hS.trans (Nat.le_ceil _)
  apply (div_le_one (Nat.cast_pos.mpr c.T_pos)).mpr
  simp only [T, Nat.cast_add, Nat.cast_one]
  linarith

theorem D_pos (c : Clock) {m : ℕ} (hm : 0 < m) : 0 < c.D m := by
  have ht := Nat.cast_pos (α := ℝ).mpr c.T_pos
  have hμ := c.mu_pos
  have hm' := Nat.cast_pos (α := ℝ).mpr hm
  apply Nat.ceil_pos.mpr
  positivity

theorem eps_nonneg (c : Clock) {m : ℕ} (_hm : 0 < m) : 0 ≤ c.eps m := by
  unfold eps
  positivity

theorem total_round_error (c : Clock) {m : ℕ} (hm : 0 < m) :
    (c.T:ℝ) * c.eps m ≤ c.mu/200 := by
  have hD := Nat.cast_pos (α := ℝ).mpr (c.D_pos hm)
  have hd : 100*(m:ℝ)*c.T/c.mu ≤ (c.D m:ℝ) := Nat.le_ceil _
  have hbound := (div_le_iff₀ c.mu_pos).mp hd
  unfold eps
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem small_round_error (c : Clock) {m : ℕ} (hm : 0 < m) :
    (c.T:ℝ)*c.eps m ≤ 1/100000 := by
  calc
    _ ≤ c.mu/200 := c.total_round_error hm
    _ ≤ (1/2^24 : ℝ)/200 := by gcongr; exact c.mu_small
    _ ≤ _ := by norm_num

theorem beta_nonneg (c : Clock) {m : ℕ} (hm : 0 < m) : 0 ≤ c.beta m := by
  have he := c.eps_nonneg hm
  unfold beta
  positivity

theorem beta_bound (c : Clock) {m : ℕ} (hm : 0 < m) : c.beta m ≤ 1/65536 := by
  have hK : (65536 : ℝ) ≤ c.K := by exact_mod_cast c.K_large
  have hhead : (1:ℝ)/(7*(c.K:ℝ)) ≤ 1/(7*65536) := by gcongr
  unfold beta
  exact (add_le_add hhead (c.small_round_error hm)).trans (by norm_num)

theorem H_pos (c : Clock) : 0 < c.H := by
  have := c.K_large
  unfold H
  omega

theorem H_le_K (c : Clock) : c.H ≤ c.K := by unfold H; omega

theorem slow_mass_lower (c : Clock) :
    (2:ℝ)^30 * 64^10 ≤ rate c.h (c.H-1) * c.T := by
  have hH := c.H_pos
  have hKH := c.H_le_K
  have hhead : 10 ≤ c.K-c.H := by
    have := c.K_large
    unfold H
    omega
  have hexp : c.K-1 = (c.K-c.H)+(c.H-1) := by omega
  have hT : (c.T:ℝ) ≠ 0 := (Nat.cast_pos.mpr c.T_pos).ne'
  have hp : (64:ℝ)^(c.H-1) ≠ 0 := by positivity
  have heq : rate c.h (c.H-1) * c.T = c.timeScale * 64^(c.K-c.H) := by
    simp only [rate, h, S, hexp, pow_add, one_div_pow]
    field_simp
  rw [heq]
  apply mul_le_mul c.scale_lower _ (by positivity) ((by norm_num : (0:ℝ) ≤ 2^30).trans c.scale_lower)
  exact pow_le_pow_right₀ (by norm_num) hhead

theorem warm_fraction (c : Clock) :
    12*(window c.h (c.H-1):ℝ)/c.T < 1/(10:ℝ)^20 := by
  have hp := rate_pos c.h_pos (c.H-1)
  have hbound := c.slow_mass_lower
  have hw := window_mul_le_nine c.h_pos c.h_le_one (c.H-1)
  apply (div_lt_iff₀ (Nat.cast_pos.mpr c.T_pos)).mpr
  apply lt_of_mul_lt_mul_right (a := rate c.h (c.H-1)) _ hp.le
  calc
    12*(window c.h (c.H-1):ℝ)*rate c.h (c.H-1) ≤ 12*9 := by linarith
    _ < (1/(10:ℝ)^20) * (2^30 * 64^10) := by norm_num
    _ ≤ _ := by
      rw [mul_assoc, mul_comm (c.T:ℝ)]
      exact mul_le_mul_of_nonneg_left hbound (by norm_num)

/-- Each schedule really reaches its first post-warm-up round. -/
theorem warm_within_horizon (c : Clock) : window c.h (c.H-1) < c.T := by
  have hT := Nat.cast_pos (α := ℝ).mpr c.T_pos
  have hw := (div_lt_iff₀ hT).mp c.warm_fraction
  have hw0 : (0:ℝ) ≤ (window c.h (c.H-1):ℝ) := by positivity
  exact_mod_cast (show (window c.h (c.H-1):ℝ) < c.T by linarith)

/-- The paper's rescaling is at most one for its target range.  Thus the
    schedule bound controls the entire additional averaged clipping loss. -/
theorem warm_penalty (c : Clock) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/5) :
    12 * ((7/4)/(2-s/(1-s))) * (1-s) * (3/20) *
        (window c.h (c.H-1):ℝ) / c.T < 1/(10:ℝ)^20 := by
  have hden : 0 < 1-s := by linarith
  have hq : s/(1-s) ≤ 1/4 := (div_le_iff₀ hden).mpr (by linarith)
  have hd : 0 < 2-s/(1-s) := by linarith
  have hscale : (7/4:ℝ)/(2-s/(1-s)) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hcoeff : 12*((7/4:ℝ)/(2-s/(1-s)))*(1-s)*(3/20) ≤ 12 :=
    calc
      _ ≤ (12*(1:ℝ))*1*(3/20) := by gcongr; linarith
      _ ≤ _ := by norm_num
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    c.warm_fraction

end
end Clock
end Feedback
