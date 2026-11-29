import Feedback.PaperMomentFilter

/-! The discarded off-diagonal tails of the column kernel, integrated over
the physical time triangle. The slow rate is indexed by j and i<j is fast. -/
open MeasureTheory Set
open scoped BigOperators Interval

namespace Feedback.DecouplingColumnTail
noncomputable section

def pairTail (p q t v : ℝ) : ℝ :=
  impulse q v t * Real.exp (-p * (t-v))

theorem pairTail_integral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    (∫ v in (0:ℝ)..t, pairTail p q t v) =
    q/(p+q) * (1-Real.exp (-(p+q)*t)) := by
  have rev := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t)
    (impulse (p+q) 0) t
  simp only [sub_self, sub_zero] at rev
  have mass : (∫ v in (0:ℝ)..t, impulse (p+q) v t) = 1-Real.exp (-(p+q)*t) := by
    simpa only [impulse, sub_zero] using rev.trans (impulse_mass (p+q) 0 t)
  rw [← mass, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [pairTail, impulse, mul_assoc, ← Real.exp_add]
  rw [show -q * (t-v) + -p * (t-v) = -(p+q)*(t-v) by ring]
  field_simp

theorem scale_ratio_sum (j : ℕ) :
    ∑ i ∈ Finset.range j, paperRate j / paperRate i ≤ 1/63 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hj : paperRate (j+1) = (1/64)*paperRate j := by
      simp only [paperRate, pow_succ]; ring
    rw [Finset.sum_range_succ, hj]
    have h : (∑ i ∈ Finset.range j, (1/64)*paperRate j / paperRate i) =
        (1/64) * ∑ i ∈ Finset.range j, paperRate j / paperRate i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h, mul_div_cancel_right₀ _ (paperRate_pos j).ne']
    linarith only [ih]

private theorem fin_prefix {K : ℕ} (j : Fin K) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.univ.filter (· < j), f i.val) = ∑ i ∈ Finset.range j.val, f i := by
  rw [Finset.sum_filter]
  change (∑ i : Fin K, if i.val < j.val then f i.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (f := fun i => if i < j.val then f i else 0),
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.trans j.isLt,h⟩

def crossTail (K : ℕ) (t v : ℝ) : ℝ :=
  (36/(K:ℝ)^2) * ∑ j : Fin K, ∑ i ∈ Finset.univ.filter (· < j),
    pairTail (paperRate i.val) (paperRate j.val) t v

private theorem integrated_crossTail (K : ℕ) (t : ℝ) :
    (∫ v in (0:ℝ)..t, crossTail K t v) =
      (36/(K:ℝ)^2) * ∑ j : Fin K, ∑ i ∈ Finset.univ.filter (· < j),
        (paperRate j.val/(paperRate i.val+paperRate j.val)) *
          (1-Real.exp (-(paperRate i.val+paperRate j.val)*t)) := by
  have h (i j : Fin K) : Continuous (pairTail (paperRate i.val) (paperRate j.val) t) := by
    unfold pairTail impulse
    fun_prop
  unfold crossTail
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ =>
    (continuous_finsetSum _ fun i _ => h i j).intervalIntegrable ..)]
  apply congrArg (fun x : ℝ => (36/(K:ℝ)^2)*x)
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun i _ => (h i j).intervalIntegrable ..)]
  exact Finset.sum_congr rfl (fun i _ => pairTail_integral (paperRate_pos i.val) (paperRate_pos j.val) t)

theorem crossTail_inner (K : ℕ) (hK : 0 < K) (t : ℝ) :
    (∫ v in (0:ℝ)..t, crossTail K t v) ≤ 36/(63*(K:ℝ)) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  rw [integrated_crossTail]
  have hj (j : Fin K) : (∑ i ∈ Finset.univ.filter (· < j),
        (paperRate j.val/(paperRate i.val+paperRate j.val)) *
          (1-Real.exp (-(paperRate i.val+paperRate j.val)*t))) ≤ 1/63 := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.filter (· < j), paperRate j.val / paperRate i.val := by
        apply Finset.sum_le_sum
        intro i _
        have hp := paperRate_pos i.val
        have hq := paperRate_pos j.val
        refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)).trans ?_
        exact div_le_div_of_nonneg_left hq.le hp (le_add_of_nonneg_right hq.le)
      _ = _ := fin_prefix j (fun i => paperRate j.val / paperRate i)
      _ ≤ _ := scale_ratio_sum j.val
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  exact (mul_le_mul_of_nonneg_left total (by positivity : (0:ℝ) ≤ 36/(K:ℝ)^2)).trans_eq
    (by field_simp)

/-- The published 36/(63K) bound for either off-diagonal cross-tail.
Both orientations yield this same sum on renaming the fast and slow indices. -/
theorem crossTail_mean (K : ℕ) (hK : 0 < K) {S : ℝ} (hS : 0 < S) :
    (∫ t in (0:ℝ)..S, ∫ v in (0:ℝ)..t, crossTail K t v)/S ≤ 36/(63*(K:ℝ)) := by
  have hi : Continuous (fun t : ℝ => ∫ v in (0:ℝ)..t, crossTail K t v) := by
    simp only [integrated_crossTail]
    fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hS.le (hi.intervalIntegrable 0 S)
    (g := fun _ => 36/(63*(K:ℝ))) intervalIntegrable_const (fun t _ => crossTail_inner K hK t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact (div_le_iff₀ hS).mpr (by linarith only [h])

def diagonal (K : ℕ) (t v : ℝ) : ℝ :=
  (36/(K:ℝ)^2) * ∑ i : Fin K, impulse (paperRate i.val) v t

private theorem integrated_diagonal (K : ℕ) (t : ℝ) :
    (∫ v in (0:ℝ)..t, diagonal K t v) =
      (36/(K:ℝ)^2) * ∑ i : Fin K, (1-Real.exp (-paperRate i.val*t)) := by
  unfold diagonal
  have hc (i : Fin K) : Continuous (fun v => impulse (paperRate i.val) v t) := by
    unfold impulse
    fun_prop
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ =>
    (hc i).intervalIntegrable ..)]
  apply congrArg (fun x : ℝ => (36/(K:ℝ)^2)*x)
  apply Finset.sum_congr rfl
  intro i _
  have rev := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t)
    (impulse (paperRate i.val) 0) t
  simp only [sub_self, sub_zero] at rev
  simpa only [impulse, sub_zero] using rev.trans (impulse_mass (paperRate i.val) 0 t)

theorem diagonal_mean (K : ℕ) (hK : 0 < K) {S : ℝ} (hS : 0 < S) :
    (∫ t in (0:ℝ)..S, ∫ v in (0:ℝ)..t, diagonal K t v)/S ≤ 36/(K:ℝ) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hi : Continuous (fun t : ℝ => ∫ v in (0:ℝ)..t, diagonal K t v) := by
    simp only [integrated_diagonal]
    fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hS.le (hi.intervalIntegrable 0 S)
    (g := fun _ => 36/(K:ℝ)) intervalIntegrable_const (fun t _ => by
      rw [integrated_diagonal]
      have ht := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin K))) =>
        sub_le_self (1:ℝ) (Real.exp_pos (-paperRate i.val*t)).le)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
      exact (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 36/(K:ℝ)^2)).trans_eq
        (by field_simp))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact (div_le_iff₀ hS).mpr (by linarith only [h])

/-- Positive physical majorant for the entire E₂ error. -/
def error (K : ℕ) (t v : ℝ) : ℝ := diagonal K t v + 2*crossTail K t v

theorem error_nonneg (K : ℕ) (t v : ℝ) : 0 ≤ error K t v := by
  have hd (i : Fin K) : 0 ≤ impulse (paperRate i.val) v t :=
    mul_nonneg (paperRate_pos _).le (Real.exp_pos _).le
  have hx (i j : Fin K) : 0 ≤ pairTail (paperRate i.val) (paperRate j.val) t v :=
    mul_nonneg (hd j) (Real.exp_pos _).le
  unfold error diagonal crossTail
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hd i))
    (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun i _ => hx i j)))

theorem error_continuous (K : ℕ) : Continuous (Function.uncurry (error K)) := by
  unfold Function.uncurry error diagonal crossTail pairTail impulse
  fun_prop

theorem error_inner_continuous (K : ℕ) :
    Continuous (fun t : ℝ => ∫ v in (0:ℝ)..t, error K t v) := by
  have hd (t : ℝ) : Continuous (diagonal K t) := by unfold diagonal impulse; fun_prop
  have hc (t : ℝ) : Continuous (crossTail K t) := by unfold crossTail pairTail impulse; fun_prop
  have he (t : ℝ) : (∫ v in (0:ℝ)..t, error K t v) =
      (∫ v in (0:ℝ)..t, diagonal K t v) + 2*(∫ v in (0:ℝ)..t, crossTail K t v) := by
    unfold error
    rw [intervalIntegral.integral_add ((hd t).intervalIntegrable 0 t)
      (((hc t).intervalIntegrable 0 t).const_mul 2), intervalIntegral.integral_const_mul]
  simp only [he, integrated_diagonal, integrated_crossTail]
  fun_prop

theorem error_mean (K : ℕ) (hK : 0 < K) {S : ℝ} (hS : 0 < S) :
    (∫ t in (0:ℝ)..S, ∫ v in (0:ℝ)..t, |error K t v|)/S ≤ 38/(K:ℝ) := by
  have hd (t : ℝ) : Continuous (diagonal K t) := by unfold diagonal impulse; fun_prop
  have hc (t : ℝ) : Continuous (crossTail K t) := by unfold crossTail pairTail impulse; fun_prop
  have hdi : Continuous (fun t : ℝ => ∫ v in (0:ℝ)..t, diagonal K t v) := by
    simp only [integrated_diagonal]
    fun_prop
  have hcr : Continuous (fun t : ℝ => ∫ v in (0:ℝ)..t, crossTail K t v) := by
    simp only [integrated_crossTail]
    fun_prop
  have hinner (t : ℝ) : (∫ v in (0:ℝ)..t, |error K t v|) =
      (∫ v in (0:ℝ)..t, diagonal K t v) + 2*(∫ v in (0:ℝ)..t, crossTail K t v) := by
    simp_rw [abs_of_nonneg (error_nonneg K t _)]
    unfold error
    rw [intervalIntegral.integral_add ((hd t).intervalIntegrable 0 t)
      (((hc t).intervalIntegrable 0 t).const_mul 2), intervalIntegral.integral_const_mul]
  simp only [hinner]
  rw [intervalIntegral.integral_add (hdi.intervalIntegrable 0 S)
    ((hcr.intervalIntegrable 0 S).const_mul 2), intervalIntegral.integral_const_mul,
    add_div, mul_div_assoc]
  refine (add_le_add (diagonal_mean K hK hS)
    (mul_le_mul_of_nonneg_left (crossTail_mean K hK hS) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  field_simp
  linarith

end
end Feedback.DecouplingColumnTail
