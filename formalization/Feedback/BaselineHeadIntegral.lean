import Feedback.ScaleIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact midpoint integration of the affine scale weights on the head bank. -/

namespace Feedback.ScaleIntegrals
open MeasureTheory Set
open scoped Interval BigOperators

/-- On the physical head cells the profile is constant and the affine
weight averages exactly to its value at the cell midpoint. -/
theorem head_affine_midpoint (c : Clock) (A : Fin c.K → ℝ) (ζ b d : ℝ) :
    (∫ x in (0:ℝ)..(2/3), (b+d*x)*(stepProfile A x-ζ)) =
      (∑ i : Fin (2*c.K/3), (b+d*((2*(i.val:ℝ)+1)/(2*(c.K:ℝ))))*
        (A ⟨i.val,by have := i.isLt; omega⟩ - ζ))/(c.K:ℝ) := by
  let H := 2*c.K/3
  let N := c.K
  let F (x : ℝ) := (b+d*x)*(stepProfile A x-ζ)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr c.K_pos
  have hH : 3*H=2*N := by cases c <;> decide
  have hlast : node N H = (2/3:ℝ) := by
    have hh : 3*(H:ℝ)=2*(N:ℝ) := by exact_mod_cast hH
    exact (div_eq_iff hN.ne').mpr (by linarith)
  let idx (i : Fin H) : Fin c.K := ⟨i.val,by have := i.isLt; dsimp [H] at this; omega⟩
  have asc (i : ℕ) : node N i ≤ node N (i+1) := by
    unfold node
    exact div_le_div_of_nonneg_right (by exact_mod_cast i.le_succ) hN.le
  have eq (i : Fin H) {x : ℝ} (hx : x ∈ Ioc (node N i.val) (node N (i.val+1))) :
      F x = (b+d*x)*(A (idx i)-ζ) := by
    change (b+d*x)*(stepProfile A x-ζ) = _
    rw [step_eq_cell A (idx i) hx]
  have integ (i : Fin H) : IntervalIntegrable F volume (node N i.val) (node N (i.val+1)) := by
    apply (intervalIntegrable_congr (g := fun x => (b+d*x)*(A (idx i)-ζ)) _).mpr
    · exact (by fun_prop : Continuous (fun x : ℝ => (b+d*x)*(A (idx i)-ζ))).intervalIntegrable ..
    · intro x hx
      exact eq i (uIoc_of_le (asc _) ▸ hx)
  have cells (i : Fin H) :
      (∫ x in node N i.val..node N (i.val+1), F x) =
        (b+d*((2*(i.val:ℝ)+1)/(2*(N:ℝ))))*(A (idx i)-ζ)/(N:ℝ) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (asc i.val)
      (g := fun x => (b+d*x)*(A (idx i)-ζ)) (fun _ hx => eq i ⟨hx.1,hx.2.le⟩),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_add
        (f := fun _ => b) (g := fun x => d*x) intervalIntegrable_const
        ((continuous_id.intervalIntegrable ..).const_mul d),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    simp only [node,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have split : (∑ i : Fin H, ∫ x in node N i.val..node N (i.val+1), F x) =
      ∫ x in (0:ℝ)..(2/3), F x := by
    rw [Fin.sum_univ_eq_sum_range (f := fun j => ∫ x in node N j..node N (j+1), F x),
      intervalIntegral.sum_integral_adjacent_intervals (a := node N) (fun j hj => integ ⟨j,hj⟩),
      hlast, show node N 0=0 by simp [node] ]
  change (∫ x in (0:ℝ)..(2/3), F x) = _
  rw [← split, Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => cells i)

end Feedback.ScaleIntegrals
