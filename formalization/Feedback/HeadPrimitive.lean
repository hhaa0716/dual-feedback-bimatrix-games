import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The positive-part moment in the joint head estimate. -/
noncomputable section
namespace Feedback.Head
open MeasureTheory Set Filter
open scoped Topology

private theorem positivePart_ac {a b : ℝ} {F : ℝ → ℝ}
    (h : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun x => max (F x) 0) a b := by
  apply squeeze_zero _ _ h
  · intro _
    exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
  · intro E
    apply Finset.sum_le_sum
    intro i _
    simpa only [id_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.id.max_const (0:ℝ)).dist_le_mul (F (E.2 i).1) (F (E.2 i).2)

/-- The exact change of variable for the truncated descending coefficient.
The argument also covers profiles with jumps and does not require strict monotonicity. -/
theorem integral_positive_coefficient_any_start {L D H : ℝ} {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 L) (hH : 0 < H) :
    (∫ x in (0:ℝ)..L, c x * max (D - H * ∫ y in (0:ℝ)..x, c y) 0) =
      ((max D 0)^2 - (max (D-H*(∫ y in (0:ℝ)..L, c y)) 0)^2) / (2*H) := by
  let T := fun x : ℝ => D-H*(∫ y in (0:ℝ)..x, c y)
  let P := fun x : ℝ => max (T x) 0
  have hI := hc.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => D) 0 L :=
    (contDiffOn_const (c := D) (n := 1)).absolutelyContinuousOnInterval
  have hT : AbsolutelyContinuousOnInterval T 0 L := hconst.sub (hI.const_mul H)
  have hP : AbsolutelyContinuousOnInterval P 0 L := positivePart_ac hT
  have hsq : AbsolutelyContinuousOnInterval (fun x => P x^2) 0 L := by
    simpa only [pow_two] using hP.fun_mul hP
  have he : (∫ x in (0:ℝ)..L, deriv (fun y => P y^2) x) =
      ∫ x in (0:ℝ)..L, (-2*H) * (c x*P x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hc.ae_hasDerivAt_integral, hP.ae_differentiableAt] with x hi hp hx
    have hmem := uIoc_subset_uIcc hx
    have ht : HasDerivAt T (-(H*c x)) x := by
      simpa only [T, Pi.sub_def, zero_sub] using
        (hasDerivAt_const x D).sub ((hi hmem 0 left_mem_uIcc).const_mul H)
    have hd := (hp hmem).hasDerivAt.pow 2
    change deriv (P^2) x = _
    by_cases hpos : 0 < T x
    · have heq : P =ᶠ[𝓝 x] T := by
        have hlocal : ∀ᶠ y in 𝓝 x, 0 < T y := ht.continuousAt (Ioi_mem_nhds hpos)
        filter_upwards [hlocal] with y hy
        exact max_eq_left hy.le
      have dp : deriv P x = -(H*c x) := (ht.congr_of_eventuallyEq heq).deriv
      rw [hd.deriv, dp]
      ring
    · have pz : P x = 0 := max_eq_right (le_of_not_gt hpos)
      rw [hd.deriv, pz]
      norm_num
  rw [hsq.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at he
  have p0 : P 0 = max D 0 := by simp [P,T]
  rw [p0] at he
  apply (eq_div_iff (by positivity : 2*H ≠ 0)).mpr
  change (∫ x in (0:ℝ)..L, c x*P x)*(2*H) = (max D 0)^2-P L^2
  linarith only [he]

theorem integral_positive_coefficient {L D H : ℝ} {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 L) (hH : 0 < H) (hD : 0 ≤ D) :
    (∫ x in (0:ℝ)..L, c x * max (D - H * ∫ y in (0:ℝ)..x, c y) 0) =
      (D^2 - (max (D-H*(∫ y in (0:ℝ)..L, c y)) 0)^2) / (2*H) := by
  simpa only [max_eq_left hD] using integral_positive_coefficient_any_start (D := D) hc hH

end Feedback.Head
