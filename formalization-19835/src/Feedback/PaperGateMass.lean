import Feedback.PaperGate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The tail cell averages telescope using the primitive 1/(4-3x).
The head contains exactly two thirds of the scales on either clock. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace Feedback

private def gatePrimitive (x : ℝ) : ℝ := (4-3*x)⁻¹

private theorem gate_tail_integral {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, paperTailDensity x) = gatePrimitive b - gatePrimitive a := by
  have hlow (x : ℝ) (hx : x ∈ uIcc a b) : 0 < 1-3*x/4 := by
    rw [uIcc_of_le hab] at hx
    linarith [hx.2]
  have hder (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt gatePrimitive (paperTailDensity x) x := by
    have hn : 4-3*x ≠ 0 := by linarith [hlow x hx]
    have h := (((hasDerivAt_id x).const_mul (3:ℝ)).const_sub (4:ℝ)).inv hn
    have heq : paperTailDensity x = -(-(3*1))/(4-3*x)^2 := by
      unfold paperTailDensity
      field_simp [hn, (hlow x hx).ne']
      ring
    rw [heq]
    exact h
  have hc : ContinuousOn paperTailDensity (uIcc a b) := by
    unfold paperTailDensity
    fun_prop (disch := intro x hx; positivity [hlow x hx])
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable

/-- Exact finite-scale mass of the head and tail gates. -/
theorem paperGate_sum (c : Clock) (buf : ℝ → ℝ) (t : ℝ) :
    (∑ k : Fin c.K, paperGate c buf k t) = (c.K:ℝ)*((1+paperGateFactor (buf t))/2) := by
  let N := c.K
  let H := 2*N/3
  let head := (3/4:ℝ)*paperGateFactor (buf t)
  let mass (j : ℕ) : ℝ := if j ≤ H then (j:ℝ)*head else
    (H:ℝ)*head + (N:ℝ)*(gatePrimitive ((j:ℝ)/N) - 1/2)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr c.K_pos
  have hexact : 3*H = 2*N := by cases c <;> decide
  have hr : 3*(H:ℝ) = 2*(N:ℝ) := by exact_mod_cast hexact
  have hhead : (H:ℝ) = 2*(N:ℝ)/3 := by linarith
  have hH' : (H:ℝ)/(N:ℝ) = 2/3 := by rw [hhead]; field_simp
  have hHN : H ≤ N := by omega
  have past (j : ℕ) (hj : H ≤ j) : mass j = (H:ℝ)*head +
      (N:ℝ)*(gatePrimitive ((j:ℝ)/N) - 1/2) := by
    by_cases hj' : j ≤ H
    · obtain rfl : j = H := Nat.le_antisymm hj' hj
      norm_num [mass, hH', gatePrimitive]
    · simp [mass, hj']
  have cell (k : Fin c.K) : paperGate c buf k t = mass (k.val+1) - mass k.val := by
    by_cases hk : k.val < H
    · have hu : k.val+1 ≤ H := by omega
      simp only [paperGate, show k.val < 2*c.K/3 from hk, if_true, mass, if_pos hu,
        if_pos hk.le, Nat.cast_add, Nat.cast_one]
      change head = _; ring
    · have hlow : H ≤ k.val := Nat.le_of_not_gt hk
      rw [past _ hlow, past _ (by omega)]
      simp only [paperGate, show ¬ k.val < 2*c.K/3 from hk, if_false, paperTailGate]
      have hb : ((k.val:ℝ)+1)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast k.isLt)
      have hab : (k.val:ℝ)/N ≤ ((k.val:ℝ)+1)/N :=
        div_le_div_of_nonneg_right (by linarith) hN.le
      rw [gate_tail_integral hab hb]
      simp only [Nat.cast_add, Nat.cast_one]
      change (N:ℝ) * _ = _; ring
  calc
    _ = ∑ k : Fin c.K, (mass (k.val+1) - mass k.val) := Finset.sum_congr rfl (fun k _ => cell k)
    _ = mass N - mass 0 := by
      rw [Fin.sum_univ_eq_sum_range (f := fun i => mass (i+1) - mass i)]
      exact Finset.sum_range_sub mass N
    _ = _ := by
      rw [past N hHN, div_self hN.ne']
      simp only [mass, Nat.zero_le, if_true, Nat.cast_zero, zero_mul, sub_zero]
      rw [hhead]
      change _ = (N:ℝ)*_
      norm_num [gatePrimitive, head]
      ring

/-- Uniform finite-scale gate mass used in the raw Volterra bound. -/
theorem paperGate_sum_le (c : Clock) (buf : ℝ → ℝ) (t : ℝ) :
    (∑ k : Fin c.K, paperGate c buf k t) ≤ (3/2:ℝ)*c.K := by
  rw [paperGate_sum, mul_comm (3/2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [(paperGateFactor_range (buf t)).2]

end Feedback


