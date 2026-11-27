import Feedback.Tail
import Feedback.TailIntegrals
import Feedback.TailPrefix

namespace Feedback
open MeasureTheory Set

/-- The tail objective on a single profile and a single prefix of the
unit interval. -/
noncomputable def tailObjective (c : ℝ → ℝ) (u v γ p : ℝ) : ℝ :=
  ((u + ∫ t in (0:ℝ)..p, ((1+t)⁻¹)^2*c t) * (v - ∫ t in (0:ℝ)..p, c t) - u*v)/4
    - γ/2 * ∫ t in (0:ℝ)..1, (c t-v)^2

theorem tailKernel_continuous :
    ContinuousOn (fun t : ℝ => ((1+t)⁻¹)^2) (uIcc 0 1) := by
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn
  intro t ht
  rw [uIcc_of_le (by norm_num)] at ht
  change 1+t ≠ 0
  linarith [ht.1]

/-- A nonnegative tail whose mean is below the head mean has no positive gain.
This uses a direct comparison of each prefix with its unweighted mass. -/
theorem tailObjective_nonpos {c : ℝ → ℝ} {u v γ p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hγ : 0 ≤ γ) (hvu : v ≤ u)
    (hc : IntervalIntegrable c volume 0 1) (hc0 : ∀ t ∈ Icc 0 1, 0 ≤ c t)
    (hv : (∫ t in (0:ℝ)..1, c t) = v) :
    tailObjective c u v γ p ≤ 0 := by
  let A := ∫ t in (0:ℝ)..p, ((1+t)⁻¹)^2 * c t
  let B := ∫ t in (0:ℝ)..p, c t
  have hsub : uIcc 0 p ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hp, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl hp'
  have hsub' : uIcc p 1 ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hp', uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc hp le_rfl
  have hab : A ≤ B := by
    apply intervalIntegral.integral_mono_on hp ((hc.continuousOn_mul tailKernel_continuous).mono_set
      hsub) (hc.mono_set hsub)
    intro t ht
    have ht' : 1 ≤ 1+t := by linarith [ht.1]
    have htpos : 0 < 1+t := by linarith
    have hi : (1+t)⁻¹ ≤ 1 := (inv_le_one₀ htpos).2 ht'
    have hsq : ((1+t)⁻¹)^2 ≤ 1 := by
      have h := mul_le_mul hi hi (inv_nonneg.mpr htpos.le) zero_le_one
      simpa only [pow_two, one_mul] using h
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsq (hc0 t ⟨ht.1, ht.2.trans hp'⟩)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hp
    (fun t ht => hc0 t ⟨ht.1, ht.2.trans hp'⟩)
  have htail : 0 ≤ ∫ t in p..1, c t := intervalIntegral.integral_nonneg hp'
    (fun t ht => hc0 t ⟨hp.trans ht.1, ht.2⟩)
  have hBv : B ≤ v := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (hc.mono_set hsub)
      (hc.mono_set hsub')
    rw [hv] at ha
    change B + _ = v at ha
    linarith
  have hprod : (u+A)*(v-B) ≤ (u+B)*(v-B) := mul_le_mul_of_nonneg_right
    (by linarith) (by linarith)
  have hgain : (u + A) * (v - B) ≤ u*v := by
    nlinarith only [hprod, mul_nonneg hB (sub_nonneg.mpr hvu), sq_nonneg B]
  have hpen := mul_nonneg hγ
    (intervalIntegral.integral_nonneg_of_forall (by norm_num : (0:ℝ) ≤ 1)
      (fun t => sq_nonneg (c t-v)) (μ := volume))
  unfold tailObjective
  change ((u+A)*(v-B)-u*v)/4 - _ ≤ 0
  linarith only [hgain, hpen]

/-- Every prefix of a nonnegative square-integrable tail with the indicated
mean satisfies the explicit joint gain–variance bound of Appendix C.5. -/
theorem tailObjective_joint {c : ℝ → ℝ} {u v γ p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hγ : 4/25 ≤ γ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v)
    (hc : IntervalIntegrable c volume 0 1)
    (he2 : IntervalIntegrable (fun t => (c t-v)^2) volume 0 1)
    (hc0 : ∀ t ∈ Icc 0 1, 0 ≤ c t)
    (hmean : (∫ t in (0:ℝ)..1, c t) = v) :
    let x := (v-u)/(4*v)
    tailObjective c u v γ p ≤
      (v-u)^2*((1+x)^2+(1-4*x)*(1+tailK x γ))/(64*tailDen x (tailK x γ)) := by
  intro x
  have hv' : 0 < 4*v := by positivity
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr huv) hv'.le
  have hx' : x ≤ 1/4 := (div_le_iff₀ hv').2 (by linarith)
  obtain ⟨hfirst, hvar⟩ := tailWeight_moments hx hx'
  let w := v - ∫ t in (0:ℝ)..p, c t
  let A := ∫ t in (0:ℝ)..p, ((1+t)⁻¹)^2*c t
  let I := ∫ t in (0:ℝ)..1, (c t-v)^2
  have h := tail_prefix (u := u) (a := (1-x)^2)
    hp hp' (show 0 < γ by linarith) tailKernel_continuous hc he2 hc0 hmean
  change (u+A)*w-2*γ*I ≤ w*(u+(1-x)^2*v+v*(∫ t in (0:ℝ)..1, tailWeight x t)) -
    w^2*((1-x)^2-(∫ t in (0:ℝ)..1, (tailWeight x t -
    (∫ y in (0:ℝ)..1, tailWeight x y))^2)/(8*γ)) at h
  rw [hfirst, hvar] at h
  apply tail_joint (w := w) hv hu huv hγ
  calc
    4*tailObjective c u v γ p+u*v = (u+A)*w-2*γ*I := by
      change 4*(((u+A)*w-u*v)/4-γ/2*I)+u*v = _
      ring
    _ ≤ _ := h

/-- Gains attainable by a nonnegative tail of mean `v` and a prefix cutoff.
This class contains the bounded profiles in Appendix C.5. -/
def tailGains (u v γ : ℝ) : Set ℝ :=
  {J | ∃ (c : ℝ → ℝ) (p : ℝ), p ∈ Icc 0 1 ∧
    IntervalIntegrable c volume 0 1 ∧
    IntervalIntegrable (fun t => (c t-v)^2) volume 0 1 ∧
    (∀ t ∈ Icc 0 1, 0 ≤ c t) ∧
    (∫ t in (0:ℝ)..1, c t) = v ∧ J = tailObjective c u v γ p}

/-- The joint bound for the supremum over both profiles and cutoffs, using
the positive part of the mean difference as in the final certificate. -/
theorem tailGains_sup_bound {u v γ : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hγ : 4/25 ≤ γ) :
    let d := max (v-u) 0
    let x := d/(4*v)
    sSup (tailGains u v γ) ≤
      d^2*((1+x)^2+(1-4*x)*(1+tailK x γ))/(64*tailDen x (tailK x γ)) := by
  intro d x
  apply csSup_le
  · refine ⟨tailObjective (fun _ => v) u v γ 0, (fun _ => v), 0,
      ⟨le_rfl, zero_le_one⟩, intervalIntegrable_const, intervalIntegrable_const,
      fun _ _ => hv.le, ?_, rfl⟩
    simp
  · rintro J ⟨c, p, hp, hc, he, hnn, hm, rfl⟩
    by_cases h : u ≤ v
    · simpa only [x, d, max_eq_left (sub_nonneg.mpr h)] using
        tailObjective_joint hp.1 hp.2 hγ hu h hv hc he hnn hm
    · have hvu : v ≤ u := le_of_lt (not_le.mp h)
      simpa [x, d, max_eq_right (sub_nonpos.mpr hvu)] using
        tailObjective_nonpos hp.1 hp.2 (show 0 ≤ γ by linarith) hvu hc hnn hm

end Feedback
