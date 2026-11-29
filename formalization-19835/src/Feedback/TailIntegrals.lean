import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open MeasureTheory Set
open scoped Interval

namespace Feedback

/-- Positive part of the reparametrized tail weight in Appendix C.5. -/
noncomputable def tailWeight (x t : ℝ) : ℝ := max (((1+t)⁻¹)^2 - (1-x)^2) 0

private theorem tailWeightContinuousOn {x a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (tailWeight x) (uIcc a b) := by
  rw [uIcc_of_le hab]
  unfold tailWeight
  fun_prop (disch := intro t ht; have := ht.1; linarith)

private theorem tailPrimitive {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    HasDerivAt (fun y : ℝ => -(1+y)⁻¹ - a*y) (((1+t)⁻¹)^2-a) t ∧
    HasDerivAt (fun y : ℝ => -((1+y)⁻¹)^3/3 + 2*a*(1+y)⁻¹ + a^2*y)
      ((((1+t)⁻¹)^2-a)^2) t := by
  have hn : 1 + t ≠ 0 := by linarith
  have H : HasDerivAt (fun y : ℝ => (1+y)⁻¹) (-1/(1+t)^2) t :=
    ((hasDerivAt_id t).const_add (1:ℝ)).inv hn
  constructor
  · convert H.neg.sub ((hasDerivAt_id t).const_mul a) using 1
    all_goals first | rfl | (simp; field_simp)
  · convert ((((H.pow 3).neg.div_const 3).add (H.const_mul (2*a))).add
      ((hasDerivAt_id t).const_mul (a^2))) using 1
    all_goals first | rfl | (simp; field_simp; ring)

/-- Both analytic constants used in the explicit tail bound, including the
centering with respect to the full interval of mass one. -/
theorem tailWeight_moments {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    (∫ t in (0:ℝ)..1, tailWeight x t) = x^2 ∧
    (∫ t in (0:ℝ)..1, (tailWeight x t - x^2)^2) = 2*x^3*(2-3*x)/3 := by
  let b := x/(1-x)
  let a := (1-x)^2
  have hp : 0 < 1-x := by linarith
  have hb : 0 ≤ b := div_nonneg hx hp.le
  have hb' : b ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hbInv : (1+b)⁻¹ = 1-x := by
    apply (inv_eq_iff_eq_inv).mpr
    dsimp [b]
    field_simp
    ring
  have hgL (t : ℝ) (ht : t ∈ uIcc 0 b) : tailWeight x t = ((1+t)⁻¹)^2 - a := by
    rw [uIcc_of_le hb] at ht
    have htpos : 0 < 1+t := by linarith [ht.1]
    have h : 1-x ≤ (1+t)⁻¹ := by
      rw [← hbInv]
      exact inv_anti₀ htpos (by linarith [ht.2])
    exact max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hp.le h 2))
  have hgR (t : ℝ) (ht : t ∈ uIcc b 1) : tailWeight x t = 0 := by
    rw [uIcc_of_le hb'] at ht
    have htpos : 0 < 1+b := by linarith
    have h : (1+t)⁻¹ ≤ 1-x := by
      rw [← hbInv]
      exact inv_anti₀ htpos (by linarith [ht.1])
    exact max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [ht.1])) h 2))
  have hL := tailWeightContinuousOn (x := x) (by norm_num : (0:ℝ) ≤ 0) hb
  have hR := tailWeightContinuousOn (x := x) hb hb'
  constructor
  · have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => -(1+y)⁻¹ - a*y)
        (f' := tailWeight x)
        (fun t ht => by
          rw [hgL t ht]
          exact (tailPrimitive ((uIcc_of_le hb ▸ ht : t ∈ Icc 0 b).1) a).1)
        hL.intervalIntegrable
    have hZero : (∫ t in b..1, tailWeight x t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) hgR]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals hL.intervalIntegrable
      hR.intervalIntegrable, hInt, hZero, hbInv]
    dsimp [a,b]
    field_simp
    ring
  · have hLc : ContinuousOn (fun t => (tailWeight x t-x^2)^2) (uIcc 0 b) :=
      (hL.sub continuousOn_const).pow 2
    have hRc : ContinuousOn (fun t => (tailWeight x t-x^2)^2) (uIcc b 1) :=
      (hR.sub continuousOn_const).pow 2
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => -((1+y)⁻¹)^3/3 + 2*(a+x^2)*(1+y)⁻¹ + (a+x^2)^2*y)
        (f' := fun t => (tailWeight x t-x^2)^2)
        (fun t ht => by
          rw [hgL t ht, sub_sub]
          exact (tailPrimitive ((uIcc_of_le hb ▸ ht : t ∈ Icc 0 b).1) (a+x^2)).2)
        hLc.intervalIntegrable
    have hConst : (∫ t in b..1, (tailWeight x t-x^2)^2) = (1-b)*x^4 := by
      rw [intervalIntegral.integral_congr (g := fun _ => x^4) (by
        intro t ht
        change (tailWeight x t-x^2)^2 = x^4
        rw [hgR t ht]
        ring)]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals hLc.intervalIntegrable
      hRc.intervalIntegrable, hInt, hConst, hbInv]
    dsimp [a,b]
    field_simp
    ring

end Feedback
