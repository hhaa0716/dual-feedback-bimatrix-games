import Feedback.Moments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A continuous weight on a filter's own state admits a primitive in the
state variable. Absolute continuity of the time path suffices even when its
forcing jumps at the finite grid boundaries. -/
open MeasureTheory Set
open scoped Interval
noncomputable section

namespace Feedback

/-- A Lipschitz outer function preserves absolute continuity when its
Lipschitz bound holds on the image of the time interval. -/
theorem ac_comp_of_dist_bound {A G : ℝ → ℝ} {l r K : ℝ} (hK : 0 ≤ K)
    (hA : AbsolutelyContinuousOnInterval A l r)
    (hg : ∀ x ∈ uIcc l r, ∀ y ∈ uIcc l r,
      dist (G (A x)) (G (A y)) ≤ K * dist (A x) (A y)) :
    AbsolutelyContinuousOnInterval (fun t => G (A t)) l r := by
  rw [absolutelyContinuousOnInterval_iff] at hA ⊢
  intro ε hε
  have hpos : 0 < K + 1 := by linarith
  obtain ⟨δ, hδ, aux⟩ := hA (ε / (K+1)) (div_pos hε hpos)
  refine ⟨δ, hδ, fun E hE hsum => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, (K+1) * dist (A (E.2 i).1) (A (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hg _ (hE.1 i hi).1 _ (hE.1 i hi).2).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    _ = (K+1) * ∑ i ∈ Finset.range E.1, dist (A (E.2 i).1) (A (E.2 i).2) :=
      (Finset.mul_sum ..).symm
    _ < ε := by
      have h := (lt_div_iff₀ hpos).mp (aux E hE hsum)
      simpa only [mul_comm (K+1)] using h

/-- The primitive evaluated at the two actual filter endpoints gives the
exact weighted ODE integral. No sign or ordering of the endpoints is needed. -/
theorem filter_primitive_eq {a A F : ℝ → ℝ} {α S : ℝ}
    (hA : AbsolutelyContinuousOnInterval A 0 S) (hode : AEFollows a A α 0 S)
    (hF : Continuous F) :
    α * (∫ t in (0:ℝ)..S, F (A t) * (a t - A t)) = ∫ u in A 0..A S, F u := by
  let G (x : ℝ) := ∫ u in A 0..x, F u
  have dG (x : ℝ) : HasDerivAt G (F x) x := intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable _ _) hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  obtain ⟨D, hD⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -D) (b := D)).exists_bound_of_continuousOn hF.continuousOn
  have hAD (x : ℝ) (hx : x ∈ uIcc 0 S) : A x ∈ Icc (-D) D :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hD x hx)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (hAD 0 left_mem_uIcc))
  have hGA : AbsolutelyContinuousOnInterval (fun t => G (A t)) 0 S := by
    refine ac_comp_of_dist_bound hB0 hA ?_
    intro x hx y hy
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := A y) (b := A x) (C := B) (f := F) (fun u hu =>
        hB u ((uIcc_subset_Icc (hAD y hy) (hAD x hx)) (uIoc_subset_uIcc hu)))
    simp only [Real.dist_eq, G]
    rw [intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)]
    simpa only [Real.norm_eq_abs] using hh
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ t in (0:ℝ)..S, deriv (fun v => G (A v)) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hode, hA.ae_differentiableAt] with t he hd ht
      have hm := uIoc_subset_uIcc ht
      change _ = deriv (G ∘ A) t
      rw [((dG _).comp t (hd hm).hasDerivAt).deriv, he hm]; ring
    _ = _ := by
      rw [hGA.integral_deriv_eq_sub]
      simp only [G, intervalIntegral.integral_same, sub_zero]

theorem filter_primitive_bound {a A F : ℝ → ℝ} {α S : ℝ}
    (hA : AbsolutelyContinuousOnInterval A 0 S) (hode : AEFollows a A α 0 S)
    (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ t ∈ uIcc 0 S, A t ∈ Icc (1/4) 4)
    (hbound : ∀ u ∈ Icc (1/4:ℝ) 4, |F u| ≤ M) :
    |α * (∫ t in (0:ℝ)..S, F (A t) * (a t - A t))| ≤ 4*M := by
  rw [filter_primitive_eq hA hode hF]
  have h0 := hr 0 left_mem_uIcc
  have hS := hr S right_mem_uIcc
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := A 0) (b := A S)
    (C := M) (f := F) (fun u hu => (Real.norm_eq_abs _).symm ▸
      hbound u ((uIcc_subset_Icc h0 hS) (uIoc_subset_uIcc hu)))
  have hl : |A S - A 0| ≤ 4 :=
    abs_le.mpr ⟨by linarith [h0.2, hS.1], by linarith [h0.1, hS.2]⟩
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (by simpa only [mul_comm 4 M] using mul_le_mul_of_nonneg_left hl hM)

end Feedback
