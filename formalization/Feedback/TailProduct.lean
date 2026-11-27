import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring

/-! The product of the two tail primitives in the physical scale coordinate. -/

namespace Feedback
open MeasureTheory Set

/-- The differential identity on the tail holds almost everywhere for every
integrable profile, including profiles with jumps at scale-cell boundaries. -/
theorem tailProduct_ae {a p U₀ V₀ : ℝ} {c w : ℝ → ℝ}
    (hc : IntervalIntegrable c volume a p)
    (hwc : IntervalIntegrable (fun t => w t*c t) volume a p) :
    let U := fun t => U₀ + ∫ y in a..t, c y
    let V := fun t => V₀ - ∫ y in a..t, w y*c y
    ∀ᵐ t : ℝ, t ∈ uIcc a p →
      HasDerivAt (fun y => U y*V y) (c t*(V t-w t*U t)) t := by
  intro U V
  filter_upwards [hc.ae_hasDerivAt_integral, hwc.ae_hasDerivAt_integral] with t h₁ h₂ ht
  have dU : HasDerivAt U (c t) t := (h₁ ht a left_mem_uIcc).const_add U₀
  have dV : HasDerivAt V (-(w t*c t)) t := (h₂ ht a left_mem_uIcc).const_sub V₀
  rw [show c t*(V t-w t*U t) = c t*V t + U t*(-(w t*c t)) by ring]
  exact dU.mul dV

/-- Integration of the product identity on any prefix gives its endpoint
gain, with the actual value of both primitives at the left endpoint. -/
theorem tailProduct_integral {a p U₀ V₀ : ℝ} {c w : ℝ → ℝ}
    (hc : IntervalIntegrable c volume a p)
    (hwc : IntervalIntegrable (fun t => w t*c t) volume a p) :
    let U := fun t => U₀ + ∫ y in a..t, c y
    let V := fun t => V₀ - ∫ y in a..t, w y*c y
    (∫ t in a..p, c t*(V t-w t*U t)) = U p*V p-U₀*V₀ := by
  intro U V
  have hconst (k : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => k) a p :=
    (LipschitzWith.const k).lipschitzOnWith.absolutelyContinuousOnInterval
  have hU : AbsolutelyContinuousOnInterval U a p :=
    (hconst U₀).add (hc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hV : AbsolutelyContinuousOnInterval V a p :=
    (hconst V₀).sub (hwc.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  calc
    _ = ∫ t in a..p, deriv (fun y => U y*V y) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [tailProduct_ae (U₀ := U₀) (V₀ := V₀) hc hwc] with t ht htp
      exact (ht (uIoc_subset_uIcc htp)).deriv.symm
    _ = U p*V p-U a*V a := (hU.fun_mul hV).integral_deriv_eq_sub
    _ = _ := by simp [U, V]

end Feedback
