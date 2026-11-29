import Feedback.TailFunctional

/-! The explicit tail relaxation needs only γ > 5/48 on the public cube.
The same square completion and prefix reduction then apply to the tail
curvature used in the restricted certificate. -/
noncomputable section
namespace Feedback35.Tail
open Feedback MeasureTheory Set

theorem tail_den_bounds {x γ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (hγ : 5/48 < γ) :
    0 ≤ tailK x γ ∧ tailK x γ < 1/4 ∧ 1/2 < tailDen x (tailK x γ) := by
  have hγ' : 0 < 12*γ := by linarith
  have hprod : x*(2-3*x) ≤ 5/16 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4 - x by linarith)
      (show 0 ≤ 5/4 - 3*x by linarith)]
  have hk : tailK x γ < 1/4 :=
    (div_lt_iff₀ hγ').2 (by linarith)
  have hk0 : 0 ≤ tailK x γ := div_nonneg
    (mul_nonneg hx (by linarith)) hγ'.le
  have hx2 : x^2 ≤ 1/16 := by
    nlinarith [sq_nonneg x, mul_nonneg (show 0 ≤ 1/4-x by linarith)
      (show 0 ≤ 1/4+x by linarith)]
  have ha : 9/16 ≤ (1-x)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/4-x by linarith)
      (show 0 ≤ 7/4-x by linarith)]
  refine ⟨hk0, hk, ?_⟩
  unfold tailDen
  nlinarith only [ha, mul_le_mul hx2 hk.le hk0 (show 0 ≤ (1:ℝ)/16 by norm_num)]

theorem tail_joint {u v γ w J : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v)
    (hγ : 5/48 < γ) :
    let x := (v-u)/(4*v)
    let a := (1-x)^2
    let Vg := 2*x^3*(2-3*x)/3
    4*J+u*v ≤ w*(u+a*v+v*x^2) - w^2*(a-Vg/(8*γ)) →
    J ≤ (v-u)^2*((1+x)^2+(1-4*x)*(1+tailK x γ))/(64*tailDen x (tailK x γ)) := by
  intro x a Vg hJ
  have hv' : 0 < 4*v := by positivity
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr huv) hv'.le
  have hx' : x ≤ 1/4 := (div_le_iff₀ hv').2 (by linarith)
  have hxdef : x*(4*v) = v-u := div_mul_cancel₀ _ hv'.ne'
  have hγ' : γ ≠ 0 := by linarith
  have hvar : a-Vg/(8*γ) = tailDen x (tailK x γ) := by
    dsimp [a, Vg, tailDen, tailK]
    field_simp
    ring
  rw [hvar] at hJ
  exact tail_parabola (by nlinarith only [hxdef])
    (lt_trans (by norm_num) (tail_den_bounds hx hx' hγ).2.2) hJ

theorem tailObjective_joint {c : ℝ → ℝ} {u v γ p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hγ : 5/48 < γ)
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

theorem tailGains_sup_bound {u v γ : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hγ : 5/48 < γ) :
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

#print axioms tailGains_sup_bound
end Feedback35.Tail
