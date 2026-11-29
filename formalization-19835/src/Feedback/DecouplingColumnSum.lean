import Mathlib.Tactic

/-! Finite-scale cancellation for the column kernel in Step 3.  The lag tail is kept
separate from the two physical filters. -/
noncomputable section
open scoped BigOperators
namespace Feedback.ColumnDecoupling

def raw {K : ℕ} (a : ℝ) (g A d : Fin K → ℝ) (I : Fin K → Fin K → ℝ) : ℝ :=
  (3/4)*a*((((∑ i, g i*A i)/(K:ℝ))*((∑ j, d j)/(K:ℝ))) -
    (∑ i, ∑ j, g i*I i j)/(K:ℝ)^2)

/-- At observation s and source v, A and g are sampled at s and B at v. -/
def coefficient {K : ℕ} (g A B : Fin K → ℝ) (i : Fin K) : ℝ :=
  ((∑ j ∈ Finset.univ.filter (i < ·), g j*A j) -
    g i*(∑ j ∈ Finset.univ.filter (· < i), B j))/(K:ℝ)

/-- Per-pair error before the outer 3a/(4K²).  The application takes
lagᵢ = 4 exp(-αᵢ(s-v)). -/
def remainder {K : ℕ} (g A d lag : Fin K → ℝ) (i j : Fin K) : ℝ :=
  if i < j then g i*d j*lag i
  else if j < i then g i*d i*lag j
  else g i*A i*d i

/-- Bounds for individual two-stage filters imply the actual raw-KY upper
bound. Both off-diagonal signs and the surviving diagonal are explicit. -/
theorem split {K : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (g A B d lag : Fin K → ℝ) (I : Fin K → Fin K → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hdiag : ∀ i, 0 ≤ I i i)
    (hfast : ∀ i j, i < j → d j*(A i-lag i) ≤ I i j)
    (hslow : ∀ i j, j < i → d i*(B j-lag j) ≤ I i j) :
    raw a g A d I ≤ (3/4)*a*((∑ j, d j*coefficient g A B j)/(K:ℝ)) +
      (3/4)*a*((∑ i, ∑ j, remainder g A d lag i j)/(K:ℝ)^2) := by
  let P (i j : Fin K) := if j < i then d j*(g i*A i) else 0
  let N (i j : Fin K) := if j < i then d i*g i*B j else 0
  have hpair (i j : Fin K) : g i*A i*d j - g i*I i j ≤
      P i j - N i j + remainder g A d lag i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · have h' := mul_le_mul_of_nonneg_left (hfast i j h) (hg i)
      simp only [P,N,remainder,if_neg (not_lt_of_gt h),if_pos h, sub_zero, zero_add]
      linarith only [h']
    · have h' := mul_nonneg (hg i) (hdiag i)
      simp [P,N,remainder]
      linarith only [h']
    · have h' := mul_le_mul_of_nonneg_left (hslow i j h) (hg i)
      simp only [P,N,remainder,if_neg (not_lt_of_gt h),if_pos h]
      linarith only [h']
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair i j))
  have hpos : (∑ i, ∑ j, P i j) =
      ∑ j, d j*(∑ i ∈ Finset.univ.filter (j < ·), g i*A i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.sum_filter]
  have hneg : (∑ i, ∑ j, N i j) =
      ∑ i, (d i*g i)*(∑ j ∈ Finset.univ.filter (· < i), B j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_filter]
  have hcoeff : (∑ i, d i*coefficient g A B i)/(K:ℝ) =
      ((∑ i, ∑ j, P i j) - (∑ i, ∑ j, N i j))/(K:ℝ)^2 := by
    rw [hpos,hneg, ← Finset.sum_sub_distrib]
    simp only [coefficient]
    simp_rw [mul_div_assoc', mul_sub, ← mul_assoc]
    rw [← Finset.sum_div]
    ring
  have hprod : (∑ i, ∑ j, g i*A i*d j) = (∑ i, g i*A i)*(∑ j, d j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum
  rw [hprod] at hsum
  have h := div_le_div_of_nonneg_right hsum (sq_nonneg (K:ℝ))
  rw [hcoeff]
  unfold raw
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (3/4:ℝ)*a by positivity)
  rw [div_mul_div_comm, ← sq, ← sub_div, ← mul_add, ← add_div]
  exact hm

theorem remainder_nonneg {K : ℕ} {g A d lag : Fin K → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 ≤ d i)
    (hlag : ∀ i, 0 ≤ lag i) (i j : Fin K) :
    0 ≤ remainder g A d lag i j := by
  unfold remainder
  split_ifs
  · exact mul_nonneg (mul_nonneg (hg _) (hd _)) (hlag _)
  · exact mul_nonneg (mul_nonneg (hg _) (hd _)) (hlag _)
  · exact mul_nonneg (mul_nonneg (hg _) (hA _)) (hd _)

/-- The diagonal carries one impulse; each off-diagonal pair carries the
slower impulse multiplied by the faster exponential tail. -/
def charge {K : ℕ} (d e : Fin K → ℝ) (i j : Fin K) : ℝ :=
  if i = j then d i else d (max i j)*e (min i j)

/-- The two ordered off-diagonal triangles have identical envelopes. -/
theorem charge_sum {K : ℕ} (d e : Fin K → ℝ) :
    (∑ i, ∑ j, charge d e i j) = (∑ i, d i) +
      2*(∑ j, ∑ i ∈ Finset.univ.filter (· < j), d j*e i) := by
  let F (j i : Fin K) := if i < j then d j*e i else 0
  have point (i j : Fin K) : charge d e i j =
      (if i = j then d i else 0) + F j i + F i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [charge,F,h,h.ne,not_lt_of_gt h,max_eq_right h.le,min_eq_left h.le]
    · simp [charge,F]
    · simp [charge,F,h,Ne.symm h.ne,not_lt_of_gt h,max_eq_left h.le,min_eq_right h.le]
  simp_rw [point]
  simp only [Finset.sum_add_distrib]
  have diag : (∑ i, ∑ j, if i=j then d i else 0) = ∑ i, d i := by simp
  have swap : (∑ i, ∑ j, F j i) = ∑ j, ∑ i, F j i := Finset.sum_comm
  have triangle : (∑ j, ∑ i, F j i) =
      ∑ j, ∑ i ∈ Finset.univ.filter (· < j), d j*e i := by
    simp only [Finset.sum_filter,F]
  rw [diag,swap,triangle]
  ring

theorem error_le_charges {K : ℕ} {a : ℝ} (ha : a ∈ Set.Icc 0 4)
    (g A d e : Fin K → ℝ) (hg : ∀ i, g i ∈ Set.Icc 0 3)
    (hA : ∀ i, A i ∈ Set.Icc 0 4) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i) :
    (3/4)*a*((∑ i, ∑ j, remainder g A d (fun k => 4*e k) i j)/(K:ℝ)^2) ≤
      36*((∑ i, ∑ j, charge d e i j)/(K:ℝ)^2) := by
  have hpair (i j : Fin K) : remainder g A d (fun k => 4*e k) i j ≤ 12*charge d e i j := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [remainder,charge,if_pos h,if_neg h.ne,max_eq_right h.le,min_eq_left h.le]
      have hu := mul_le_mul_of_nonneg_right (hg i).2 (mul_nonneg (hd j) (he i))
      linarith only [hu]
    · simp only [remainder,charge,lt_irrefl,↓reduceIte]
      have hu := mul_le_mul (hg i).2 (hA i).2 (hA i).1 (by norm_num)
      exact mul_le_mul_of_nonneg_right (hu.trans (by norm_num)) (hd i)
    · simp only [remainder,charge,if_neg (not_lt_of_gt h),if_pos h,if_neg (Ne.symm h.ne),
        max_eq_left h.le,min_eq_right h.le]
      have hu := mul_le_mul_of_nonneg_right (hg i).2 (mul_nonneg (hd i) (he j))
      linarith only [hu]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpair i j))
  simp only [← Finset.mul_sum] at hsum
  have hc : (3/4:ℝ)*a ≤ 3 := by linarith [ha.2]
  have hnon : 0 ≤ (∑ i, ∑ j, remainder g A d (fun k => 4*e k) i j)/(K:ℝ)^2 := by
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      remainder_nonneg (fun k => (hg k).1) (fun k => (hA k).1) hd
        (fun k => mul_nonneg (by norm_num) (he k)) i j) (sq_nonneg _)
  have h := mul_le_mul hc (div_le_div_of_nonneg_right hsum (sq_nonneg (K:ℝ))) hnon (by norm_num)
  exact h.trans_eq (by ring)

end Feedback.ColumnDecoupling
