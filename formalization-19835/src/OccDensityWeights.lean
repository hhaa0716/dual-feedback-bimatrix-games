import Feedback.PotentialBuffer

/-! The actual probability assigned to a scale by the normalized slow tail.
The cumulative mass at the left endpoint of a cell is at most one sixth of
the cell mass times the number of scales. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace Feedback.Occ35

/-- Cumulative mass over scale cells with index strictly less than `j`. -/
def tailCDF (c : Clock) (j : ℕ) : ℝ :=
  if j < 2*c.K/3 then 0 else 2 / (4 - 3 * (j:ℝ) / c.K) - 1

/-- Cell mass in the actual weighted slow mean of the paper. -/
def tailMass (c : Clock) (k : Fin c.K) : ℝ :=
  if k.val < 2*c.K/3 then 0 else (2/(c.K:ℝ)) * paperTailGate c k

private theorem integral_density {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, paperTailDensity x) = (4-3*b)⁻¹ - (4-3*a)⁻¹ := by
  have hlow (x : ℝ) (hx : x ∈ uIcc a b) : 0 < 1-3*x/4 := by
    rw [uIcc_of_le hab] at hx
    linarith [hx.2]
  have hder (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => (4-3*t)⁻¹) (paperTailDensity x) x := by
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

private theorem headRatio (c : Clock) : ((2*c.K/3:ℕ):ℝ) / c.K = 2/3 := by
  have h : 3*(2*c.K/3) = 2*c.K := by cases c <;> decide
  have hr : (3:ℝ)*((2*c.K/3:ℕ):ℝ) = 2*(c.K:ℝ) := by exact_mod_cast h
  have hp : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  apply (div_eq_iff hp.ne').mpr
  linarith

theorem tailCDF_zero (c : Clock) : tailCDF c 0 = 0 := by
  have h : 0 < 2*c.K/3 := by cases c <;> decide
  simp [tailCDF,h]

theorem tailCDF_full (c : Clock) : tailCDF c c.K = 1 := by
  have h : ¬ c.K < 2*c.K/3 := by omega
  have hp : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  simp only [tailCDF, if_neg h]
  field_simp
  ring

theorem tailMass_step (c : Clock) (i : Fin c.K) :
    tailMass c i = tailCDF c (i.val+1) - tailCDF c i.val := by
  let H := 2*c.K/3
  by_cases h : i.val < H
  · have hz : tailMass c i = 0 := if_pos h
    rw [hz]
    by_cases next : i.val+1 < H
    · simp [tailCDF, show i.val < 2*c.K/3 from h, show i.val+1 < 2*c.K/3 from next]
    · have eq : i.val+1 = H := by omega
      rw [show tailCDF c i.val = 0 from if_pos h, eq]
      simp only [tailCDF, H, lt_self_iff_false, if_false]
      rw [mul_div_assoc,headRatio]
      norm_num
  · have next : ¬i.val+1 < H := by omega
    simp only [tailMass,tailCDF, if_neg (show ¬i.val<2*c.K/3 from h),
      if_neg (show ¬i.val+1<2*c.K/3 from next), Nat.cast_add, Nat.cast_one]
    have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
    have hb : ((i.val:ℝ)+1)/c.K ≤ 1 := (div_le_one hK).mpr (by exact_mod_cast i.isLt)
    have hab : (i.val:ℝ)/c.K ≤ ((i.val:ℝ)+1)/c.K :=
      div_le_div_of_nonneg_right (by linarith) hK.le
    rw [paperTailGate, integral_density hab hb]
    rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
    simp only [mul_div_assoc]
    ring

theorem tailMass_nonneg (c : Clock) (i : Fin c.K) : 0 ≤ tailMass c i := by
  unfold tailMass
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (paperTailGate_range c i).1

theorem tailMass_sum (c : Clock) : ∑ i : Fin c.K, tailMass c i = 1 := by
  simp_rw [tailMass_step]
  rw [Fin.sum_univ_eq_sum_range (f := fun i => tailCDF c (i+1)-tailCDF c i)]
  rw [Finset.sum_range_sub,tailCDF_zero,tailCDF_full,sub_zero]

theorem tailMass_prefix (c : Clock) (i : Fin c.K) :
    ∑ j ∈ Finset.Iio i, tailMass c j = tailCDF c i.val := by
  let F (j : ℕ) := tailCDF c (min j i.val)
  have hsub (j : Fin c.K) :
      (if j < i then tailMass c j else 0) = F (j.val+1)-F j.val := by
    by_cases h : j < i
    · rw [if_pos h,tailMass_step]
      have hh : j.val+1 ≤ i.val := h
      have hh' : j.val ≤ i.val := Nat.le_of_lt (show j.val < i.val from h)
      simp only [F,min_eq_left hh,min_eq_left hh']
    · rw [if_neg h]
      have hh : i.val ≤ j.val := le_of_not_gt h
      simp [F,min_eq_right hh,min_eq_right (show i.val≤j.val+1 by omega)]
  have hf : Finset.Iio i = Finset.univ.filter (fun j : Fin c.K => j < i) := by
    ext j
    simp
  rw [hf,Finset.sum_filter]
  simp_rw [hsub]
  rw [Fin.sum_univ_eq_sum_range (f := fun j => F (j+1)-F j),Finset.sum_range_sub]
  simp [F,tailCDF_zero]

theorem tailMass_prefix_le (c : Clock) (i : Fin c.K) :
    tailCDF c i.val ≤ (c.K:ℝ)*tailMass c i/6 := by
  by_cases h : i.val < 2*c.K/3
  · simp [tailCDF,tailMass,h]
  have hK : (0:ℝ)<c.K := Nat.cast_pos.mpr c.K_pos
  have hl : 2/3 ≤ (i.val:ℝ)/c.K := by
    rw [← headRatio c]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt h) hK.le
  have hr : ((i.val:ℝ)+1)/c.K ≤ 1 := (div_le_one hK).mpr (by exact_mod_cast i.isLt)
  let D := 4-3*((i.val:ℝ)/c.K)
  let E := 4-3*(((i.val:ℝ)+1)/c.K)
  have hstep : E = D-3/(c.K:ℝ) := by dsimp [E,D]; ring
  have hp : 0 < E := by dsimp [E]; linarith
  have hd : E ≤ D := by rw [hstep]; linarith [show 0 < 3/(c.K:ℝ) by positivity]
  have hd' : 0 < D := hp.trans_le hd
  have hdiff : 0 ≤ 2-D := by dsimp [D]; linarith
  have hbase : (2-D)*E ≤ 1 :=
    (mul_le_mul_of_nonneg_left hd hdiff).trans (by nlinarith [sq_nonneg (1-D)])
  have nex : ¬i.val+1 < 2*c.K/3 := by omega
  rw [tailMass_step]
  simp only [tailCDF,if_neg h,if_neg nex,Nat.cast_add,Nat.cast_one,mul_div_assoc]
  change 2/D-1 ≤ (c.K:ℝ)*(((2/E-1)-(2/D-1))/6)
  have diff : (c.K:ℝ)*(D-E)=3 := by
    rw [hstep]
    field_simp
    ring
  field_simp [hp.ne',hd'.ne']
  nlinarith

theorem tailMass_Iio_le (c : Clock) (i : Fin c.K) :
    ∑ j ∈ Finset.Iio i, tailMass c j ≤ (c.K:ℝ)*tailMass c i/6 := by
  rw [tailMass_prefix]
  exact tailMass_prefix_le c i

theorem tailMass_le (c : Clock) (i : Fin c.K) : tailMass c i ≤ 6/(c.K:ℝ) := by
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  unfold tailMass
  split_ifs
  · positivity
  · calc
      (2/(c.K:ℝ))*paperTailGate c i ≤ (2/(c.K:ℝ))*3 :=
        mul_le_mul_of_nonneg_left (paperTailGate_range c i).2 (by positivity)
      _ = _ := by ring

theorem tailMass_mean (c : Clock) (A : Fin c.K → ℝ) :
    ∑ i, tailMass c i * A i =
      (2/(c.K:ℝ)) * ∑ i ∈ paperTailScales c, paperTailGate c i * A i := by
  rw [paperTailScales,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val < 2*c.K/3
  · simp [tailMass,h,show ¬2*c.K/3 ≤ i.val from Nat.not_le.mpr h]
  · simp [tailMass,h,Nat.le_of_not_lt h,mul_assoc]

theorem tailMass_mean_paperFullTail {m n : ℕ} {s v : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s v) (t : ℝ) :
    ∑ i : Fin c.K, tailMass c i * MatrixRun.paperBranch c z i.val t =
      MatrixRun.paperFullTail c z t :=
  tailMass_mean c _

end Feedback.Occ35
