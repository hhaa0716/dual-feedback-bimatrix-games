import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unrestricted concave-parabola bound in Appendix C.5. -/
namespace Feedback

noncomputable def tailK (x γ : ℝ) := x * (2 - 3*x) / (12*γ)

noncomputable def tailDen (x k : ℝ) := (1-x)^2 - x^2*k

theorem tail_den_bounds {x γ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (hγ : 4/25 ≤ γ) :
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

theorem tail_parabola {x v u k w J : ℝ} (hu : u = v*(1-4*x))
    (hden : 0 < tailDen x k)
    (hJ : 4*J + u*v ≤ w*(u+(1-x)^2*v+v*x^2) - w^2*tailDen x k) :
    J ≤ (v-u)^2*((1+x)^2+(1-4*x)*(1+k))/(64*tailDen x k) := by
  let L := u+(1-x)^2*v+v*x^2
  let D := tailDen x k
  have h1 : 4*D*(w*L-w^2*D) ≤ L^2 := by
    nlinarith only [sq_nonneg (2*D*w-L)]
  have h2 : 4*D*(4*J+u*v) ≤ L^2 :=
    (mul_le_mul_of_nonneg_left hJ (by change 0 ≤ 4*tailDen x k; positivity)).trans h1
  have hid : 4*(L^2-4*D*(u*v)) = (v-u)^2*((1+x)^2+(1-4*x)*(1+k)) := by
    dsimp [L, D, tailDen]
    rw [hu]
    ring
  apply (le_div_iff₀ (by positivity)).2
  change J*(64*D) ≤ _
  nlinarith only [h2, hid]

/-- The explicit joint bound for a tail profile after centering and square
completion. The remaining mass can be any real, so no maximizer is needed. -/
theorem tail_joint {u v γ w J : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v)
    (hγ : 4/25 ≤ γ) :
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

end Feedback
