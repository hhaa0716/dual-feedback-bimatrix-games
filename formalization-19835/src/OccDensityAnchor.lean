import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Feedback.Occ35

/-- Linear majorant for the deficit at a selected index in a sample of size
`n`. This holds for every center and every branch deficit in the unit interval. -/
theorem deficit_phi_tangent (n : ℕ) {m z : ℝ} (hm : m ≤ 1) (hz : z ≤ 1) :
    1-(1-m)^n ≤ (1-(1-z)^n) + (n:ℝ)*(1-z)^(n-1)*(m-z) := by
  have h := pow_add_mul_le_add_pow (a:=1-z) (b:=z-m) (by linarith) (by linarith) n
  rw [show 1-z+(z-m) = 1-m by ring] at h
  linarith only [h]

/-- The fixed anchor has unit sensitivity to its deficit; if the slope at
the chosen center is at least one, the same linear majorant pays for it. -/
theorem anchored_deficit_tangent (n : ℕ) {ρ g a m z : ℝ} (hρa : 0 ≤ ρ*a)
    (hg : 0 ≤ g) (hm : m ≤ 1) (hz : z ≤ 1)
    (hd : 1 ≤ (n:ℝ)*(1-z)^(n-1)) :
    ρ*a + g*(1-(1-m)^n) ≤ g*(1-(1-z)^n) +
      (n:ℝ)*(1-z)^(n-1)*(ρ*a+g*m-g*z) := by
  linarith only [mul_le_mul_of_nonneg_left (deficit_phi_tangent n hm hz) hg,
    mul_nonneg (sub_nonneg.mpr hd) hρa]

end Feedback.Occ35
