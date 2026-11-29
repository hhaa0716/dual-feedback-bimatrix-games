import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar projections of the rounded geometric filter update.  The error is
    in the units of a payoff column with entries between zero and one. -/

namespace Feedback

/-- Absolute movement of a branch over a window, using both its bounded range
and the per-step update. Only steps taken within the window are needed. -/
theorem branch_distance (x q : ℕ → ℝ) (p ε : ℝ) (t d : ℕ)
    (hp : 0 ≤ p) (hε : 0 ≤ ε)
    (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1)
    (hstep : ∀ k, t ≤ k → k < t+d →
      |x (k+1)-((1-p)*x k+p*q k)| ≤ ε) :
    |x (t+d)-x t| ≤ min 1 ((d:ℝ)*p) + d*ε := by
  have small : |x (t+d)-x t| ≤ (d:ℝ) * p + d*ε := by
    induction d with
    | zero => simp
    | succ d ih =>
      have prev := ih (fun k hk hk' => hstep k hk (by omega))
      have err := abs_le.mp (hstep (t+d) (by omega) (by omega))
      have old := abs_le.mp prev
      have low : -1 ≤ q (t+d)-x (t+d) := by
        linarith [(hx (t+d)).2, (hq (t+d)).1]
      have high : q (t+d)-x (t+d) ≤ 1 := by
        linarith [(hx (t+d)).1, (hq (t+d)).2]
      push_cast
      rw [← Nat.add_assoc t d 1]
      apply abs_le.mpr
      constructor
      · nlinarith only [old.1, err.1, mul_le_mul_of_nonneg_left low hp]
      · nlinarith only [old.2, err.2, mul_le_mul_of_nonneg_left high hp]
  have unit : |x (t+d)-x t| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [(hx (t+d)).1, (hx (t+d)).2, (hx t).1, (hx t).2])
  rcases le_total 1 ((d:ℝ)*p) with h | h
  · rw [min_eq_left h]
    exact unit.trans (le_add_of_nonneg_right (by positivity))
  · simpa only [min_eq_right h] using small

/-- A lower bound on every feedback in a recent window survives in the branch
with the mass of that window, up to all rounding errors. -/
theorem branch_retention (x q : ℕ → ℝ) (p ε L : ℝ) (t d : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) (hx : 0 ≤ x t)
    (hstep : ∀ k, t ≤ k → k < t+d →
      |x (k+1)-((1-p)*x k+p*q k)| ≤ ε)
    (hq : ∀ k, t ≤ k → k < t+d → L ≤ q k) :
    (1-(1-p)^d)*L - d*ε ≤ x (t+d) := by
  induction d with
  | zero => simpa using hx
  | succ d ih =>
    have prev := ih (fun k hk hk' => hstep k hk (by omega))
      (fun k hk hk' => hq k hk (by omega))
    have err := (abs_le.mp (hstep (t+d) (by omega) (by omega))).1
    have left := mul_le_mul_of_nonneg_left prev (sub_nonneg.mpr hp1)
    have right := mul_le_mul_of_nonneg_left (hq (t+d) (by omega) (by omega)) hp
    rw [pow_succ]
    push_cast
    rw [← Nat.add_assoc t d 1]
    nlinarith only [left, right, err, mul_nonneg hp (mul_nonneg (Nat.cast_nonneg d) hε)]

/-- A finite geometric window that spans at least eight decay times retains
at least the paper's rational lower bound on its mass. -/
theorem branch_mass (p : ℝ) (d : ℕ) (_hp : 0 < p) (hp1 : p ≤ 1)
    (hpd : 8 ≤ (d:ℝ)*p) : (2499:ℝ)/2500 ≤ 1-(1-p)^d := by
  have hbase : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hexp : (2500:ℝ) ≤ Real.exp 8 := by
    have h : (27:ℝ)/10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) h 8
    calc
      (2500:ℝ) ≤ ((27:ℝ)/10)^8 := by norm_num
      _ ≤ (Real.exp 1)^8 := hpow
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have horig : (1-p)^d ≤ Real.exp (-(8:ℝ)) := calc
    (1-p)^d ≤ (Real.exp (-p))^d := pow_le_pow_left₀ (sub_nonneg.mpr hp1) hbase d
    _ = Real.exp ((d:ℝ)*(-p)) := (Real.exp_nat_mul (-p) d).symm
    _ ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg] at horig
  have hi : (Real.exp 8)⁻¹ ≤ (1:ℝ)/2500 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp
  linarith [horig.trans hi]

/-- The window used in the schedules of Appendix C. -/
theorem branch_mass_ceil (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    (2499:ℝ)/2500 ≤ 1-(1-p)^⌈8/p⌉₊ := by
  apply branch_mass p _ hp hp1
  exact (div_le_iff₀ hp).mp (Nat.le_ceil (8/p))

end Feedback
