import Feedback.HeadWeight
import Feedback.HeadTrapezoid
import Feedback.Cube.Objective

/-! Identify the head variance and the frozen positive-part integral with
the respective terms of the published cube. -/
noncomputable section
namespace Feedback.HeadBudget
open MeasureTheory Set
open Feedback.HeadWeight

theorem cube_variance {c : ℝ → ℝ} {z u v : ℝ}
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hlo : ∀ x ∈ Icc 0 (2/3:ℝ), 1/4 ≤ c x) (hu : 1/4 ≤ u) (hv : 1/4 ≤ v) :
    let f := Cube.gate z
    let θ := min (1/2) (4*Cube.posPart (z-3/4))
    (135*f/1024)*variance (residual (active c f u v) θ) ≤ Cube.headVariance z u v := by
  intro f θ
  have hθ : 0 ≤ θ := le_min (by norm_num)
    (mul_nonneg (by norm_num) (le_max_left 0 _))
  have hθ' : θ ≤ 1/2 := min_le_left _ _
  have hf : 0 ≤ f := (by norm_num : (0:ℝ) ≤ 1).trans (Cube.gate_bounds z).1
  have gen : (135*f/1024)*variance (residual (active c f u v) θ) ≤
      Cube.generalVariance z := by
    apply (general_head_budget hc hθ hθ' hf u v).trans_eq
    unfold Cube.generalVariance
    dsimp [f,θ]
    ring
  unfold Cube.headVariance
  split_ifs with h
  · refine le_min gen ?_
    have hf1 : f = 1 := Cube.gate_eq_one (by linarith [h.1])
    have hθ0 : θ = 0 := by
      norm_num [θ,Cube.posPart,max_eq_left (sub_nonpos.mpr h.1)]
    have low := variance_low (c := c) hc hlo (by linarith : 1/2 ≤ u+v) h.2
    have hr : residual (active c 1 u v) 0 = weight (active c 1 u v) := by
      funext x
      simp [HeadWeight.residual]
    rw [hf1,hθ0,hr,mul_one]
    simpa only [Cube.smallVariance,Cube.posPart,max_comm ((u+v)/2-1/4) 0] using low
  · exact gen

theorem cube_trapezoid (f u v : ℝ) :
    (3/16:ℝ)*(∫ x in (0:ℝ)..(2/3:ℝ),
      max ((v+f*u-2*f)/2 + 3*f/2*((1-u)*x)) 0) ≤
        Cube.trapezoid24 ((v+f*u-2*f)/2) ((v-f*u)/2) :=
  HeadTrapezoid.frozen_integral f u v

end Feedback.HeadBudget
