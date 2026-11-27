import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! Number of remainder divisions performed by the Euclidean algorithm.
The two-step estimate uses only the second input, so the first pair need
not be sorted. -/
namespace Feedback.HostEuclidSteps

def steps (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else 1 + steps b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

@[simp] theorem steps_zero (a : ℕ) : steps a 0 = 0 := by
  rw [steps]
  simp

theorem steps_succ (a b : ℕ) (hb : 0 < b) :
    steps a b = 1 + steps b (a % b) := by
  rw [steps, dif_neg hb.ne']

/-- If a second remainder division is needed, its output is at most half
the preceding divisor. -/
theorem two_mod_half (a b : ℕ) (hr : 0 < a % b) : 2 * (b % (a % b)) ≤ b := by
  by_cases hb : b = 0
  · simp [hb]
  have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have h₁ := Nat.mod_lt b hr
  have h₂ : b % (a % b) ≤ b - (a % b) := by
    rw [Nat.mod_eq_sub_mod hlt.le]
    exact Nat.mod_le _ _
  omega

/-- With divisor at most 2^B, at most 2B+2 divisions are performed.
Zero divisors terminate without a division. -/
theorem steps_bound (a b B : ℕ) (hb : b ≤ 2 ^ B) : steps a b ≤ 2 * B + 2 := by
  induction B generalizing a b with
  | zero =>
    rw [pow_zero] at hb
    have h : b = 0 ∨ b = 1 := by omega
    rcases h with rfl | rfl
    · simp
    · rw [steps_succ a 1 Nat.zero_lt_one, Nat.mod_one, steps_zero]
      decide
  | succ B ih =>
    by_cases hz : b = 0
    · simp [hz]
    rw [steps_succ a b (Nat.pos_of_ne_zero hz)]
    by_cases hr : a % b = 0
    · simp [hr]
    have hr' := Nat.pos_of_ne_zero hr
    have hpair := two_mod_half a b hr'
    have hcap : b % (a % b) ≤ 2 ^ B := by
      rw [pow_succ] at hb
      omega
    rw [steps_succ b (a % b) hr']
    have hremaining := ih (a % b) (b % (a % b)) hcap
    omega

end Feedback.HostEuclidSteps
