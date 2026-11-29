import Feedback.RawSignal

/-! The time removed by the two consecutive slow-branch warm-ups.
Paper scale K−32 has zero-based index K−33.  The extra cell in
`earlyCells` permits either endpoint convention for interpolation. -/

noncomputable section
namespace Feedback.SlowWarmup

def slowIndex (c : Clock) : ℕ := c.K - 33

def P (c : Clock) : ℕ := ⌈(10:ℝ)^16 / rate c.h (slowIndex c)⌉₊

def earlyCells (c : Clock) : ℕ := 2 * P c + 1

theorem rate_times_horizon (c : Clock) :
    rate c.h (slowIndex c) * c.T = c.timeScale * 64^32 := by
  have hK := c.K_large
  have hexp : c.K - 1 = 32 + slowIndex c := by unfold slowIndex; omega
  have hT : (c.T:ℝ) ≠ 0 := (Nat.cast_pos.mpr c.T_pos).ne'
  have hp : (64:ℝ)^(slowIndex c) ≠ 0 := by positivity
  simp only [rate, Clock.h, Clock.S, hexp, pow_add, one_div_pow]
  field_simp

theorem mass_le_P_mul (c : Clock) :
    (10:ℝ)^16 ≤ (P c:ℝ) * rate c.h (slowIndex c) :=
  (div_le_iff₀ (rate_pos c.h_pos _)).mp (Nat.le_ceil _)

theorem P_mul_le (c : Clock) :
    (P c:ℝ) * rate c.h (slowIndex c) ≤ 10^16 + 1 := by
  have hp := rate_pos c.h_pos (slowIndex c)
  have hp1 := rate_le_one c.h_pos c.h_le_one (slowIndex c)
  have hc : (P c:ℝ) < (10:ℝ)^16 / rate c.h (slowIndex c) + 1 := by
    apply Nat.ceil_lt_add_one
    positivity
  have he := mul_lt_mul_of_pos_right hc hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at he
  linarith

theorem original_window_le_P (c : Clock) : window c.h (c.H-1) ≤ P c := by
  have hK := c.K_large
  have hi : c.H-1 ≤ slowIndex c := by unfold Clock.H slowIndex; omega
  refine (window_mono c.h_pos hi).trans ?_
  apply Nat.ceil_le_ceil
  exact div_le_div_of_nonneg_right (by norm_num) (rate_pos c.h_pos _).le

theorem early_fraction :
    (earlyCells Clock.long:ℝ) / Clock.long.T < 2 / (10:ℝ)^52 := by
  set c := Clock.long
  have hp := rate_pos c.h_pos (slowIndex c)
  have hp1 := rate_le_one c.h_pos c.h_le_one (slowIndex c)
  have hP := P_mul_le c
  have hmass : rate c.h (slowIndex c) * c.T = (2:ℝ)^36 * 64^32 :=
    rate_times_horizon c
  apply (div_lt_iff₀ (Nat.cast_pos.mpr c.T_pos)).mpr
  apply lt_of_mul_lt_mul_right (a := rate c.h (slowIndex c)) _ hp.le
  calc
    (earlyCells c:ℝ) * rate c.h (slowIndex c) ≤ 2*(10^16+1)+1 := by
      simp only [earlyCells, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        add_mul, one_mul, mul_assoc]
      linarith
    _ < (2/(10:ℝ)^52) * ((2:ℝ)^36 * 64^32) := by norm_num
    _ = _ := by rw [← hmass, mul_assoc, mul_comm (c.T:ℝ)]

theorem early_lt_horizon : earlyCells Clock.long < Clock.long.T := by
  have hf := early_fraction.trans (by norm_num : (2:ℝ)/10^52 < 1)
  exact_mod_cast (div_lt_one (Nat.cast_pos.mpr Clock.long.T_pos)).mp hf

def split (c : Clock) : ℝ := (earlyCells c:ℝ) * c.h

theorem split_fraction (c : Clock) : split c / c.S = (earlyCells c:ℝ) / c.T := by
  unfold split Clock.h
  field_simp [c.S_pos.ne']

theorem long_split_fraction : split Clock.long / Clock.long.S < 2 / (10:ℝ)^52 :=
  (split_fraction Clock.long).trans_lt early_fraction

theorem long_split_range :
    0 ≤ split Clock.long ∧ split Clock.long < Clock.long.S := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) Clock.long.h_pos.le, ?_⟩
  apply (div_lt_one Clock.long.S_pos).mp
  exact long_split_fraction.trans (by norm_num)

/-- Including the terminal endpoint, a physical time beyond the split
    belongs to an executed round beyond both warm-up periods. -/
theorem physicalIndex_after_split {t : ℝ} (ht : split Clock.long ≤ t) :
    earlyCells Clock.long ≤ MatrixRun.physicalIndex Clock.long t := by
  apply le_min
  · exact Nat.le_floor ((le_div_iff₀ Clock.long.h_pos).mpr ht)
  · have hE := early_lt_horizon
    omega

end Feedback.SlowWarmup
