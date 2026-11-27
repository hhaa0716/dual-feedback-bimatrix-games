import Feedback.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The source-time scale coefficients in the fourth step of the Volterra
comparison. Indices start at zero. The signed column coefficient can be
negative even when all gate values and filtered slopes are positive. -/
noncomputable section
open Set
open MeasureTheory
open scoped BigOperators Interval
namespace Feedback.ScaleCoefficients

def row (K H i : ℕ) (f : ℝ) : ℝ :=
  if i < H then (3/4)*f*(1-3*(i:ℝ)/(2*K)) else 0

def column {K : ℕ} (g A : Fin K → ℝ) (i : Fin K) : ℝ :=
  (3/(4*(K:ℝ))) * ((∑ j ∈ Finset.univ.filter (i < ·), g j * A j) -
    g i * ∑ j ∈ Finset.univ.filter (· < i), A j)

/-- The actual signed coefficients cost at most six times the tracking error
at one scale. Only the upper bound on the signed column coefficient is needed. -/
theorem positive_parts_le_six {K : ℕ} (hK : 0 < K) (H : ℕ) (f : ℝ)
    (g A : Fin K → ℝ) (hf : f ∈ Icc 0 2) (hg : ∀ j, 0 ≤ g j)
    (hA : ∀ j, A j ∈ Icc 0 4) (hmass : ∑ j, g j ≤ (3/2:ℝ)*K)
    (i : Fin K) : max (row K H i.val f) 0 + max (column g A i) 0 ≤ 6 := by
  have hKP : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hu : row K H i.val f ≤ 3/2 := by
    unfold row
    split
    · have h := mul_le_mul_of_nonneg_left (show 1-3*(i.val:ℝ)/(2*K) ≤ 1 from sub_le_self _ (by positivity))
        (show 0 ≤ (3/4:ℝ)*f by linarith [hf.1])
      linarith [hf.2]
    · norm_num
  have hpart : (∑ j ∈ Finset.univ.filter (i < ·), g j * A j) ≤ ∑ j, g j * A j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => mul_nonneg (hg j) (hA j).1
  have htotal : (∑ j, g j * A j) ≤ (∑ j, g j)*4 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hA j).2 (hg j)
  have hhead : 0 ≤ g i * ∑ j ∈ Finset.univ.filter (· < i), A j :=
    mul_nonneg (hg i) (Finset.sum_nonneg fun j _ => (hA j).1)
  have hv : column g A i ≤ 9/2 := by
    unfold column
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h1 : max (row K H i.val f) 0 ≤ 3/2 := max_le hu (by norm_num)
  have h2 : max (column g A i) 0 ≤ 9/2 := max_le hv (by norm_num)
  linarith

theorem reference_le_six {K : ℕ} (hK : 0 < K) (H : ℕ) (f : ℝ)
    (g A : Fin K → ℝ) (hf : f ∈ Icc 0 2) (hg : ∀ j, 0 ≤ g j)
    (hA : ∀ j, A j ∈ Icc 0 4) (hmass : ∑ j, g j ≤ (3/2:ℝ)*K)
    (i : Fin K) : Support.reference (row K H i.val f) (column g A i) ≤ 6 := by
  have h := positive_parts_le_six hK H f g A hf hg hA hmass i
  have h3 := le_min (le_max_right (row K H i.val f) 0) (le_max_right (column g A i) 0)
  unfold Support.reference
  linarith

/-- Both ends of the range used to trade the backward filter for its
forward counterpart. The weight may be any common separating weight. -/
theorem scaled_value_range {K : ℕ} (hK : 0 < K) (H : ℕ) (f : ℝ)
    (g A : Fin K → ℝ) (hf : f ∈ Icc 0 2) (hg : ∀ j, 0 ≤ g j)
    (hA : ∀ j, A j ∈ Icc 0 4) (hmass : ∑ j, g j ≤ (3/2:ℝ)*K)
    (i : Fin K) {η b κ : ℝ} (he : 0 < η) (he' : η < 1)
    (hb : b ∈ Icc 0 1) (hk : κ ∈ Icc 0 1) :
    κ*Support.value η b (row K H i.val f) (column g A i) ∈ Icc 0 6 := by
  let U := row K H i.val f
  let V := column g A i
  have hf0 : Support.feasible η b 0 0 := by
    simp [Support.feasible, sub_nonneg.mpr hb.2]
  have hpos := Support.bound (U:=U) (V:=V) he he' hf0
  simp only [mul_zero, add_zero] at hpos
  have hcost : 0 ≤ b*min (max U 0/(1-η)) (max V 0/η) :=
    mul_nonneg hb.1 (le_min (div_nonneg (le_max_right _ _) (by linarith))
      (div_nonneg (le_max_right _ _) he.le))
  have hsum : max U 0 + max V 0 ≤ 6 := positive_parts_le_six hK H f g A hf hg hA hmass i
  have hu : Support.value η b U V ≤ 6 := by unfold Support.value; linarith only [hcost, hsum]
  exact ⟨mul_nonneg hk.1 hpos, (mul_le_mul_of_nonneg_right hk.2 hpos).trans (by simpa using hu)⟩

/-- A primitive of the gate, measured in units of one discrete cell. -/
def gatePrimitive (K H : ℕ) (f : ℝ) (j : ℕ) : ℝ :=
  if j ≤ H then (3/4)*f*j else
    (3/4)*f*H + (K:ℝ)/4 * ((1-3*(j:ℝ)/(4*K))⁻¹ - (1-3*(H:ℝ)/(4*K))⁻¹)

def cellGate (K H : ℕ) (f : ℝ) (j : Fin K) : ℝ :=
  gatePrimitive K H f (j.val+1) - gatePrimitive K H f j.val

theorem cellGate_head {K H : ℕ} (f : ℝ) (j : Fin K) (hj : j.val < H) :
    cellGate K H f j = 3/4*f := by
  simp only [cellGate, gatePrimitive, if_pos (show j.val+1 ≤ H by omega), if_pos hj.le,
    Nat.cast_add, Nat.cast_one]
  ring

theorem cellGate_tail {K H : ℕ} (f : ℝ) (j : Fin K) (hj : H ≤ j.val) :
    cellGate K H f j =
      (K:ℝ)/4 * ((1-3*((j.val:ℝ)+1)/(4*K))⁻¹ - (1-3*(j.val:ℝ)/(4*K))⁻¹) := by
  simp only [cellGate, gatePrimitive, if_neg (show ¬j.val+1 ≤ H by omega), Nat.cast_add,
    Nat.cast_one]
  split_ifs with h
  · obtain rfl : j.val = H := by omega
    ring
  · ring

theorem cellGate_nonneg {K H : ℕ} (f : ℝ) (hf : 0 ≤ f) (j : Fin K) :
    0 ≤ cellGate K H f j := by
  by_cases hj : j.val < H
  · rw [cellGate_head f j hj]
    positivity
  rw [cellGate_tail f j (by omega)]
  have h1 : (j.val:ℝ)+1 ≤ K := by exact_mod_cast j.isLt
  have hK := (show 0 < (K:ℝ) by exact_mod_cast (show 0 < K by have := j.isLt; omega))
  have h0 : 0 < 1-3*((j.val:ℝ)+1)/(4*K) := by
    apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    linarith
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  apply inv_anti₀ h0
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The tail primitive has mass one half; the head has mass f/2. -/
theorem cellGate_mass {K H : ℕ} (hK : 0 < K) (hH : 3*H=2*K) (f : ℝ) :
    (∑ j : Fin K, cellGate K H f j) = ((f+1)/2)*K := by
  have h0 : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have hh : 3*(H:ℝ)=2*K := by exact_mod_cast hH
  have hr : (1:ℝ)-3*(H:ℝ)/(4*K)=1/2 := by field_simp; linarith
  have hk' : (1:ℝ)-3*(K:ℝ)/(4*K)=1/4 := by field_simp; ring
  unfold cellGate
  rw [Fin.sum_univ_eq_sum_range (f:=fun j => gatePrimitive K H f (j+1)-gatePrimitive K H f j),
    Finset.sum_range_sub]
  simp only [gatePrimitive, if_neg (show ¬K ≤ H by omega), if_pos (Nat.zero_le H),
    Nat.cast_zero, mul_zero, sub_zero, hr, hk']
  norm_num
  linear_combination f/4*hh

/-- Replacing the two coefficients in a cell while keeping the fixed source
weight costs at most 297/K after multiplying by the profile (at most four). -/
theorem scaled_cell_error {K : ℕ} {η b κ c U V U' V' : ℝ}
    (hη : 0 < η) (hη' : η < 1) (hb : 0 ≤ b) (hbη : b ≤ η) (hbη' : b ≤ 1-η)
    (hκ : κ ∈ Icc 0 1) (hc : c ∈ Icc 0 4)
    (hu : |U-U'| ≤ 9/(4*(K:ℝ))) (hv : |V-V'| ≤ 72/(K:ℝ)) :
    |c*(κ*Support.value η b U V) - c*(κ*Support.value η b U' V')| ≤ 297/(K:ℝ) := by
  have h1 := Support.lipschitz hη hη' hb hbη hbη' U V U' V'
  have h2 : c*κ ≤ 4 := by nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hκ.2), hc.2]
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg hκ.1,
    ← mul_assoc]
  calc
    _ ≤ 4*(9/(4*(K:ℝ))+72/(K:ℝ)) :=
      mul_le_mul h2 (h1.trans (add_le_add hu hv)) (abs_nonneg _)
        (by norm_num)
    _ = _ := by ring

/-- Moving from the left end of a head cell to any point in the cell
preserves the published row-coefficient allowance. -/
theorem row_cell_error {K H : ℕ} (hK : 0 < K) (i : Fin K)
    {f x : ℝ} (hf : f ∈ Icc 0 2)
    (hx : (i.val:ℝ)/K ≤ x) (hx' : x ≤ ((i.val:ℝ)+1)/K) :
    |row K H i.val f - (if i.val < H then 3/4*f*(1-3*x/2) else 0)| ≤ 9/(4*(K:ℝ)) := by
  have hp : (0:ℝ)<K := Nat.cast_pos.mpr hK
  unfold row
  split_ifs
  · have he : 3/4*f*(1-3*(i.val:ℝ)/(2*K)) - 3/4*f*(1-3*x/2) =
        (9/8*f)*(x-(i.val:ℝ)/K) := by ring
    rw [he, abs_of_nonneg (mul_nonneg (by linarith [hf.1]) (sub_nonneg.mpr hx))]
    have hdiff : x-(i.val:ℝ)/K ≤ 1/(K:ℝ) := by rw [add_div] at hx'; linarith
    calc
      _ ≤ (9/4 : ℝ)*(1/K) := mul_le_mul (by linarith [hf.2]) hdiff
        (sub_nonneg.mpr hx) (by norm_num)
      _ = _ := by ring
  · simp only [sub_self, abs_zero]
    positivity

/-- Error of the signed column coefficient after exact decomposition of the
two integrals into full cells and one partial cell. Here P is the integral
of the slope up to the start of the present cell, and V is the weighted
slope integral over the later full cells. -/
theorem column_cell_error {K : ℕ} (hK : 0 < K) {P V g φ dV dP : ℝ}
    (hP : P ∈ Icc 0 4) (hφ : φ ∈ Icc 0 3)
    (hclose : |φ-g| ≤ 18/(K:ℝ)) (hv : dV ∈ Icc 0 (12/(K:ℝ)))
    (hp : dP ∈ Icc 0 (4/(K:ℝ))) :
    |(3/4)*(V - g*P) - (3/4)*(V+dV-φ*(P+dP))| ≤ 72/(K:ℝ) := by
  have hh : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hc : |(φ-g)*P| ≤ (18/(K:ℝ))*4 := by
    rw [abs_mul, abs_of_nonneg hP.1]
    exact mul_le_mul hclose hP.2 hP.1 (by positivity)
  have he : 0 ≤ φ*dP := mul_nonneg hφ.1 hp.1
  have he' : φ*dP ≤ 3*(4/(K:ℝ)) := mul_le_mul hφ.2 hp.2 hp.1 (by norm_num)
  have heq : (3/4)*(V-g*P) - (3/4)*(V+dV-φ*(P+dP)) =
      (3/4)*((φ-g)*P - dV + φ*dP) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3/4)]
  have hcoef : |(φ-g)*P - dV + φ*dP| ≤ 96/(K:ℝ) := by
    apply abs_le.mpr
    constructor
    · have h1 := (abs_le.mp hc).1
      have h2 := hv.2
      simp only [div_eq_mul_inv] at h1 h2 ⊢
      linarith [show 0 ≤ (K:ℝ)⁻¹ by positivity]
    · have h1 := (abs_le.mp hc).2
      simp only [div_eq_mul_inv] at h1 he' ⊢
      linarith [hv.1, show 0 ≤ (K:ℝ)⁻¹ by positivity]
  calc
    _ ≤ (3/4)*(96/(K:ℝ)) := mul_le_mul_of_nonneg_left hcoef (by norm_num)
    _ = _ := by ring

def tailDensity (x : ℝ) : ℝ := (3/16)*(1-3*x/4)⁻¹^2

theorem tailDensity_lipschitz {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    |tailDensity x-tailDensity y| ≤ 18*|x-y| := by
  let a := 1-3*x/4
  let b := 1-3*y/4
  have ha : 1/4 ≤ a := by dsimp [a]; linarith
  have hb : 1/4 ≤ b := by dsimp [b]; linarith
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have ha' : a⁻¹ ≤ 4 := by rw [← one_div]; exact (div_le_iff₀ hap).mpr (by linarith)
  have hb' : b⁻¹ ≤ 4 := by rw [← one_div]; exact (div_le_iff₀ hbp).mpr (by linarith)
  have hp : a⁻¹*b⁻¹ ≤ 16 :=
    (mul_le_mul ha' hb' (inv_nonneg.mpr hbp.le) (by norm_num)).trans_eq (by norm_num)
  have he : a⁻¹-b⁻¹ = (3/4*(x-y))*(a⁻¹*b⁻¹) := by
    field_simp [hap.ne', hbp.ne']
    dsimp [a,b]
    ring
  have hdiff : |a⁻¹-b⁻¹| ≤ 12*|x-y| := by
    rw [he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3/4),
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hap.le) (inv_nonneg.mpr hbp.le))]
    nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (x-y))]
  change |(3/16)*a⁻¹^2-(3/16)*b⁻¹^2| ≤ _
  rw [← mul_sub, sq_sub_sq, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3/16), abs_mul,
    abs_of_nonneg (add_nonneg (inv_nonneg.mpr hap.le) (inv_nonneg.mpr hbp.le))]
  have h := mul_le_mul hdiff (show a⁻¹+b⁻¹ ≤ 8 by linarith)
    (add_nonneg (inv_nonneg.mpr hap.le) (inv_nonneg.mpr hbp.le))
    (show 0 ≤ 12*|x-y| by positivity)
  linarith

/-- The discrete gate is the actual mean of the continuous gate on a cell.
The oscillation needs to hold only away from the left endpoint. -/
theorem cell_mean_error {K : ℕ} (hK : 0 < K) {l r x D : ℝ} {φ : ℝ → ℝ}
    (hlen : r-l=1/(K:ℝ)) (hφ : IntervalIntegrable φ volume l r)
    (hd : ∀ y ∈ Ioc l r, |φ x - φ y| ≤ D) :
    |φ x - (K:ℝ)*(∫ y in l..r, φ y)| ≤ D := by
  have hk : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have hlr : l ≤ r := by linarith [show 0 ≤ 1/(K:ℝ) by positivity]
  have he : (∫ y in l..r, φ x-φ y) = (r-l)*φ x-(∫ y in l..r, φ y) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hφ, intervalIntegral.integral_const,
      smul_eq_mul]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=l) (b:=r)
    (f:=fun y => φ x-φ y) (C:=D) (Filter.Eventually.of_forall fun y hy => by
      rw [Set.uIoc_of_le hlr] at hy
      exact hd y hy)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlr), he, hlen] at hb
  have hi : (K:ℝ)*(1/K)=1 := by field_simp
  calc
    _ = |(K:ℝ)*((1/K)*φ x-(∫ y in l..r, φ y))| := by
      rw [mul_sub, ← mul_assoc, hi, one_mul]
    _ ≤ (K:ℝ)*(D*(1/K)) := by
      rw [abs_mul, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left hb hk.le
    _ = D := by field_simp

/-- In the first tail cell the value of the head gate at 2/3 is excluded
from the oscillation estimate. It is harmless for the cell integral. -/
theorem gate_cell_error {K H : ℕ} (hH : 3*H=2*K) (f : ℝ) (i : Fin K)
    {x : ℝ} (hx : x ∈ Ioc ((i.val:ℝ)/K) (((i.val:ℝ)+1)/K))
    (φ : ℝ → ℝ) (hφ : IntervalIntegrable φ volume ((i.val:ℝ)/K) (((i.val:ℝ)+1)/K))
    (heq : ∀ y, φ y = if y ≤ 2/3 then (3/4)*f else 3/(16*(1-3*y/4)^2)) :
    |φ x - (K:ℝ)*(∫ y in ((i.val:ℝ)/K)..(((i.val:ℝ)+1)/K), φ y)| ≤ 18/(K:ℝ) := by
  have hK := Fin.pos i
  have hk : (0:ℝ)<K := Nat.cast_pos.mpr hK
  have hh : 3*(H:ℝ)=2*K := by exact_mod_cast hH
  have hr : ((i.val:ℝ)+1)/K ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast i.isLt)
  apply cell_mean_error hK (by ring) hφ
  intro y hy
  rw [heq x, heq y]
  by_cases h : i.val < H
  · have ih : (i.val:ℝ)+1 ≤ H := by exact_mod_cast h
    have hc : ((i.val:ℝ)+1)/K ≤ 2/3 := (div_le_iff₀ hk).mpr (by linarith)
    rw [if_pos (hx.2.trans hc), if_pos (hy.2.trans hc), sub_self, abs_zero]
    positivity
  · have ih : (H:ℝ) ≤ i.val := by exact_mod_cast (Nat.le_of_not_gt h)
    have hc : 2/3 ≤ (i.val:ℝ)/K := (le_div_iff₀ hk).mpr (by linarith)
    rw [if_neg (not_le.mpr (hc.trans_lt hx.1)), if_neg (not_le.mpr (hc.trans_lt hy.1))]
    have hf (z : ℝ) : 3/(16*(1-3*z/4)^2)=tailDensity z := by
      simp only [tailDensity, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
      ring
    rw [hf, hf]
    have hall := tailDensity_lipschitz (hx.2.trans hr) (hy.2.trans hr)
    have hw : |x-y| ≤ (1:ℝ)/K := by
      have hin : ((i.val:ℝ)+1)/K = (i.val:ℝ)/K+1/K := by ring
      exact abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hy.1,hx.2]⟩
    exact hall.trans ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by ring))

/-- Summing the error integrals adds no factor K: each of the K panels has
length exactly 1/K. Endpoints can carry either adjacent gate or slope value. -/
theorem bank_cell_replacement {K : ℕ} (hK : 0 < K) {D : ℝ} (F : Fin K → ℝ → ℝ)
    (hF : ∀ i x, x ∈ Ioc ((i.val:ℝ)/K) (((i.val:ℝ)+1)/K) → |F i x| ≤ D) :
    |∑ i : Fin K, ∫ x in ((i.val:ℝ)/K)..(((i.val:ℝ)+1)/K), F i x| ≤ D := by
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hi (i : Fin K) :
      |∫ x in ((i.val:ℝ)/K)..(((i.val:ℝ)+1)/K), F i x| ≤ D*(1/(K:ℝ)) := by
    have hlr : (i.val:ℝ)/K ≤ ((i.val:ℝ)+1)/K := by gcongr; linarith
    have b := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a:=(i.val:ℝ)/K) (b:=((i.val:ℝ)+1)/K) (f:=F i) (C:=D)
      (Filter.Eventually.of_forall fun x hx => by
        rw [Set.uIoc_of_le hlr] at hx
        exact hF i x hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlr)] at b
    convert b using 1
    ring
  calc
    _ ≤ ∑ i : Fin K, |∫ x in ((i.val:ℝ)/K)..(((i.val:ℝ)+1)/K), F i x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, D*(1/(K:ℝ)) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp; field_simp

end Feedback.ScaleCoefficients
