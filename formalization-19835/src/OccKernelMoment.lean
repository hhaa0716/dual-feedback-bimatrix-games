import OccKernelDef
import Mathlib.Analysis.SpecificLimits.Normed

namespace Feedback.OccKernel

/-- The lag counts the first step, so its mean is the reciprocal rate. -/
theorem geom_first_moment {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun d : ℕ => p * (1-p)^d * ((d : ℝ) + 1)) (1/p) := by
  have hr : ‖1-p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp1)]
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).mul_left p
  have hvalue : p * (1 / (1 - (1 - p)) ^ (1 + 1)) = 1 / p := by
    rw [sub_sub_cancel]
    field_simp [hp.ne']
  rw [hvalue] at h
  apply h.congr_fun
  intro d
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  ring

end Feedback.OccKernel
