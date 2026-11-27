import Feedback.PaperGate
import Feedback.ScaleCoefficients
import Feedback.Kernel
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Step 3 of the Volterra reduction. The signed row coefficient after
collapsing off-diagonal kernels is evaluated using the actual discrete gates.
Scale indices start at zero; the gate prefix excludes the present scale. -/
noncomputable section
open Set
open scoped BigOperators Interval
namespace Feedback.DecouplingGate

def eta {K : ℕ} (g : Fin K → ℝ) (i : Fin K) : ℝ :=
  g i - 3/(4*(K:ℝ)) * ((∑ j ∈ Finset.univ.filter (· < i), g j) + (i.val:ℝ)*g i)

theorem paperTailGate_eq_primitive (c : Clock) (k : Fin c.K) :
    paperTailGate c k =
      (c.K:ℝ)/4 * ((1-3*((k.val:ℝ)+1)/(4*c.K))⁻¹ - (1-3*(k.val:ℝ)/(4*c.K))⁻¹) := by
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  let l := (k.val:ℝ)/c.K
  let r := ((k.val:ℝ)+1)/c.K
  have hr : r ≤ 1 := (div_le_one hK).mpr (by exact_mod_cast k.isLt)
  have hlr : l ≤ r := div_le_div_of_nonneg_right (by linarith) hK.le
  have hh (x : ℝ) (hx : x ∈ uIcc l r) : 0 < 1-3*x/4 := by
    rw [uIcc_of_le hlr] at hx
    linarith [hx.2]
  have hc : ContinuousOn paperTailDensity (uIcc l r) := by
    unfold paperTailDensity
    fun_prop (disch := intro t ht; positivity [hh t ht])
  have hder (x : ℝ) (hx : x ∈ uIcc l r) :
      HasDerivAt (fun t : ℝ => (1-3*t/4)⁻¹/4) (paperTailDensity x) x := by
    have hu := (((hasDerivAt_id x).const_mul (3:ℝ)).div_const 4).const_sub 1
    have heq : paperTailDensity x = -(-(3*1/4))/(1-3*x/4)^2/4 := by
      unfold paperTailDensity
      field_simp [(hh x hx).ne']
      ring
    rw [heq]
    exact (hu.inv (hh x hx).ne').div_const 4
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable
  change (c.K:ℝ)*(∫ x in l..r, paperTailDensity x) = _
  rw [hi]
  dsimp [l,r]
  ring_nf

theorem paperGate_eq_cell (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (i : Fin c.K) :
    paperGate c buf i t = ScaleCoefficients.cellGate c.K (2*c.K/3) (paperGateFactor (buf t)) i := by
  by_cases h : i.val < 2*c.K/3
  · rw [paperGate, if_pos h, ScaleCoefficients.cellGate_head _ _ h]
  · rw [paperGate, if_neg h, ScaleCoefficients.cellGate_tail _ _ (by omega),
      paperTailGate_eq_primitive]

theorem prefix_cellGate {K H : ℕ} (f : ℝ) (i : Fin K) :
    (∑ j ∈ Finset.univ.filter (· < i), ScaleCoefficients.cellGate K H f j) =
      ScaleCoefficients.gatePrimitive K H f i.val := by
  let P := ScaleCoefficients.gatePrimitive K H f
  have hsum : (∑ j ∈ Finset.univ.filter (· < i), ScaleCoefficients.cellGate K H f j) =
      ∑ j ∈ Finset.range i.val, (P (j+1) - P j) := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · exact fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ h => Fin.ext h
    · intro j hj
      have hi := Finset.mem_range.mp hj
      exact ⟨⟨j, hi.trans i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
    · exact fun _ _ => rfl
  rw [hsum, Finset.sum_range_sub]
  simp [P, ScaleCoefficients.gatePrimitive]

private theorem head_ratio (c : Clock) : 3*(2*c.K/3) = 2*c.K := by cases c <;> decide

theorem paper_eta_head (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (i : Fin c.K)
    (hi : i.val < 2*c.K/3) :
    eta (fun j => paperGate c buf j t) i =
      ScaleCoefficients.row c.K (2*c.K/3) i.val (paperGateFactor (buf t)) := by
  simp only [eta, paperGate_eq_cell, prefix_cellGate, ScaleCoefficients.cellGate_head _ _ hi,
    ScaleCoefficients.gatePrimitive, if_pos hi.le, ScaleCoefficients.row, if_pos hi]
  ring

theorem paper_eta_head_nonneg (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (i : Fin c.K)
    (hi : i.val < 2*c.K/3) : 0 ≤ eta (fun j => paperGate c buf j t) i := by
  rw [paper_eta_head c buf t i hi, ScaleCoefficients.row, if_pos hi]
  have hh := head_ratio c
  have hp : 3*(i.val:ℝ) ≤ 2*c.K := by exact_mod_cast (show 3*i.val ≤ 2*c.K by omega)
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [(paperGateFactor_range (buf t)).1]))
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp))

private theorem primitive_tail {K H j : ℕ} (f : ℝ) (hH : H ≤ j) :
    ScaleCoefficients.gatePrimitive K H f j = (3/4)*f*H +
      (K:ℝ)/4 * ((1-3*(j:ℝ)/(4*K))⁻¹-(1-3*(H:ℝ)/(4*K))⁻¹) := by
  unfold ScaleCoefficients.gatePrimitive
  split_ifs with h
  · obtain rfl : j=H := by omega
    ring
  · rfl

/-- The positive endpoint discrepancy is an explicit multiple of the true
tail cell average. The remaining term is nonpositive for every admissible
value of the buffered gate. -/
theorem paper_eta_tail_eq (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (i : Fin c.K)
    (hi : 2*c.K/3 ≤ i.val) :
    eta (fun j => paperGate c buf j t) i =
      3/(4*(c.K:ℝ))*paperTailGate c i - (3/8)*(paperGateFactor (buf t)-1) := by
  let H := 2*c.K/3
  let f := paperGateFactor (buf t)
  let l := 1-3*(i.val:ℝ)/(4*c.K)
  let r := 1-3*((i.val:ℝ)+1)/(4*c.K)
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  have hh : 3*(H:ℝ) = 2*c.K := by exact_mod_cast head_ratio c
  have hHalf : 1-3*(H:ℝ)/(4*c.K) = 1/2 := by field_simp; linarith
  have hr' : (i.val:ℝ)+1 ≤ c.K := by exact_mod_cast i.isLt
  have hr : 0 < r := by
    dsimp [r]; apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hl : 0 < l := by
    dsimp [l]; apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hwidth : l-r = 3/(4*(c.K:ℝ)) := by dsimp [l,r]; ring
  have hpref : (∑ j ∈ Finset.univ.filter (· < i), paperGate c buf j t) =
      (3/4)*f*H + (c.K:ℝ)/4*(l⁻¹-2) := by
    simp only [paperGate_eq_cell, prefix_cellGate]
    rw [primitive_tail _ hi]
    dsimp only [H] at hHalf
    rw [hHalf]
    norm_num [f,H,l]
  have hg : paperTailGate c i = (c.K:ℝ)/4 * (r⁻¹-l⁻¹) := paperTailGate_eq_primitive c i
  have hmid : (paperTailGate c i)*r = 3/16*l⁻¹ := by
    rw [hg]
    field_simp [hr.ne',hl.ne']
    have hw := (eq_div_iff (show (4*(c.K:ℝ)) ≠ 0 by positivity)).mp hwidth
    nlinarith only [hw]
  have hcoeff : 1-3/(4*(c.K:ℝ))*(i.val:ℝ)-3/(4*(c.K:ℝ)) = r := by dsimp [r]; ring
  rw [eta, hpref, paperGate, if_neg (not_lt_of_ge hi)]
  change _ = _ - (3/8)*(f-1)
  have hH' : (H:ℝ) = (2/3)*(c.K:ℝ) := by linarith
  have hpart : 3/(4*(c.K:ℝ))*((3/4)*f*H + (c.K:ℝ)/4*(l⁻¹-2)) =
      3/8*(f-1) + 3/16*l⁻¹ := by
    rw [hH']
    field_simp [hK.ne',hl.ne']
    ring
  linear_combination hmid + (paperTailGate c i)*hcoeff - hpart

theorem paper_eta_tail_le (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (i : Fin c.K)
    (hi : 2*c.K/3 ≤ i.val) :
    eta (fun j => paperGate c buf j t) i ≤ 9/(4*(c.K:ℝ)) := by
  rw [paper_eta_tail_eq c buf t i hi]
  have hg := mul_le_mul_of_nonneg_left (paperTailGate_range c i).2
    (show 0 ≤ (3:ℝ)/(4*c.K) by positivity)
  rw [show (3:ℝ)/(4*c.K)*3 = 9/(4*c.K) by ring] at hg
  linarith only [hg,(paperGateFactor_range (buf t)).1]

/-- Replacing the signed row coefficient by its retained head adds only a
positive 9/(4K) tail allowance. -/
theorem paper_eta_le_row (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (i : Fin c.K) :
    eta (fun j => paperGate c buf j t) i ≤
      ScaleCoefficients.row c.K (2*c.K/3) i.val (paperGateFactor (buf t)) +
        (if i.val < 2*c.K/3 then 0 else 9/(4*(c.K:ℝ))) := by
  by_cases hi : i.val < 2*c.K/3
  · rw [paper_eta_head c buf t i hi, if_pos hi, add_zero]
  · simp only [ScaleCoefficients.row, if_neg hi, zero_add]
    exact paper_eta_tail_le c buf t i (by omega)

/-- The positive raw-to-retained discrepancy integrated over all preceding
source times costs at most 9/K at each observation time t. -/
theorem paper_tail_loss_le (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (slope : ℝ)
    (hs : 0 ≤ slope ∧ slope ≤ 4) (α : Fin c.K → ℝ) :
    let δ := fun i : Fin c.K => max 0 (eta (fun j => paperGate c buf j t) i -
      ScaleCoefficients.row c.K (2*c.K/3) i.val (paperGateFactor (buf t)))
    (∫ u in (0:ℝ)..t, (slope/c.K) * ∑ i, δ i * impulse (α i) 0 u) ≤ 9/(c.K:ℝ) := by
  intro δ
  have hK : 0 < (c.K:ℝ) := Nat.cast_pos.mpr c.K_pos
  have hd (i : Fin c.K) : δ i ≤ 9/(4*(c.K:ℝ)) := by
    apply max_le (by positivity)
    have h := paper_eta_le_row c buf t i
    split_ifs at h <;> linarith only [h, show 0 ≤ 9/(4*(c.K:ℝ)) by positivity]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => ?_)]
  · calc
      _ ≤ (slope/(c.K:ℝ)) * ∑ _i : Fin c.K, 9/(4*(c.K:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hs.1 hK.le)
        apply Finset.sum_le_sum
        intro i _
        rw [intervalIntegral.integral_const_mul, impulse_mass]
        exact (mul_le_of_le_one_right (le_max_left _ _)
          (sub_le_self _ (Real.exp_pos _).le)).trans (hd i)
      _ = slope*(9/(4*(c.K:ℝ))) := by simp; field_simp
      _ ≤ 4*(9/(4*(c.K:ℝ))) := mul_le_mul_of_nonneg_right hs.2 (by positivity)
      _ = 9/(c.K:ℝ) := by ring
  · exact (show Continuous (fun u => δ i * impulse (α i) 0 u) by unfold impulse; fun_prop).intervalIntegrable _ _

end Feedback.DecouplingGate
