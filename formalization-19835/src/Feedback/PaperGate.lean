import Feedback.Clocks
import Feedback.Moments

/-! The exact head gate and the averages of the tail density in Appendix C.3. -/
open MeasureTheory Set
open scoped Interval NNReal

namespace Feedback
noncomputable section

def paperGateFactor (x : ℝ) : ℝ :=
  min (43/25) (1 + (47/50)*max (x-7/8) 0 - (6/25)*max (x-53/50) 0)

private theorem factor_order {x y : ℝ} (h : x ≤ y) :
    paperGateFactor x ≤ paperGateFactor y ∧ paperGateFactor y - paperGateFactor x ≤ y-x := by
  have step {p r : ℝ} (hp : p ≤ r) :
      max (y-r) 0 - max (x-r) 0 ≤ max (y-p) 0 - max (x-p) 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  have inc (p : ℝ) :
      0 ≤ max (y-p) 0 - max (x-p) 0 ∧ max (y-p) 0 - max (x-p) 0 ≤ y-x := by
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  have hu := inc (7/8)
  have hv := inc (53/50)
  have huv := step (p := 7/8) (r := 53/50) (by norm_num)
  unfold paperGateFactor
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem paperGateFactor_range (x : ℝ) : paperGateFactor x ∈ Icc 1 (43/25) := by
  refine ⟨?_, min_le_left _ _⟩
  unfold paperGateFactor
  simp only [le_min_iff, max_def]
  split_ifs <;> constructor <;> linarith

theorem paperGateFactor_lipschitz : LipschitzWith 1 paperGateFactor := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with h | h
  · obtain ⟨h₁,h₂⟩ := factor_order h
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · obtain ⟨h₁,h₂⟩ := factor_order h
    simpa only [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h)] using h₂

def paperTailDensity (x : ℝ) : ℝ := 3/(16*(1-3*x/4)^2)

theorem paperTailDensity_range {x : ℝ} (hx : x ∈ Icc 0 1) :
    paperTailDensity x ∈ Icc 0 3 := by
  have h : 1/4 ≤ 1-3*x/4 := by linarith [hx.2]
  have hd : 1/(16:ℝ) ≤ (1-3*x/4)^2 := by
    calc
      (1/(16:ℝ)) = (1/4:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h 2
  unfold paperTailDensity
  constructor
  · positivity
  · apply (div_le_iff₀ (by linarith : 0 < 16*(1-3*x/4)^2)).mpr
    linarith

/-- Average over one grid cell, including the factor reciprocal to its length. -/
def paperTailGate (c : Clock) (k : Fin c.K) : ℝ :=
  c.K * ∫ x in ((k.val:ℝ)/c.K)..(((k.val:ℝ)+1)/c.K), paperTailDensity x

theorem paperTailGate_range (c : Clock) (k : Fin c.K) : paperTailGate c k ∈ Icc 0 3 := by
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  let l := (k.val:ℝ)/c.K
  let r := ((k.val:ℝ)+1)/c.K
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hr : r ≤ 1 := (div_le_one hK).mpr (by exact_mod_cast k.isLt)
  have hlr : l ≤ r := div_le_div_of_nonneg_right (by linarith) hK.le
  have hdom (x : ℝ) (hx : x ∈ Icc l r) : x ∈ Icc 0 1 := ⟨hl.trans hx.1, hx.2.trans hr⟩
  have hc : ContinuousOn paperTailDensity (uIcc l r) := by
    rw [uIcc_of_le hlr]
    unfold paperTailDensity
    fun_prop (disch := intro t ht; have := (hdom t ht).2; positivity [show 0 < 1-3*t/4 by linarith])
  change 0 ≤ c.K * (∫ x in l..r, paperTailDensity x) ∧ _ ≤ _
  constructor
  · refine mul_nonneg hK.le (intervalIntegral.integral_nonneg hlr fun x hx => ?_)
    exact (paperTailDensity_range (hdom x hx)).1
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hlr hc.intervalIntegrable
      (g := fun _ : ℝ => (3:ℝ)) intervalIntegrable_const
      (fun x hx => (paperTailDensity_range (hdom x hx)).2)
    calc
      paperTailGate c k ≤ (c.K:ℝ) * (∫ _x in l..r, (3:ℝ)) := mul_le_mul_of_nonneg_left hi hK.le
      _ = 3 := by simp [l,r,intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring

def paperGate (c : Clock) (buf : ℝ → ℝ) (k : Fin c.K) (t : ℝ) : ℝ :=
  if k.val < 2*c.K/3 then (3/4)*paperGateFactor (buf t) else paperTailGate c k

def gateDerivativeBound (c : Clock) (k : Fin c.K) (β : ℝ) : ℝ :=
  if k.val < 2*c.K/3 then 3*β else 0

theorem paperGate_range (c : Clock) (buf : ℝ → ℝ) (k : Fin c.K) (t : ℝ) :
    paperGate c buf k t ∈ Icc 0 3 := by
  unfold paperGate
  split_ifs
  · obtain ⟨hl,hu⟩ := paperGateFactor_range (buf t)
    constructor <;> linarith
  · exact paperTailGate_range c k

theorem paperGate_measurable (c : Clock) (k : Fin c.K) {buf : ℝ → ℝ} (hb : Measurable buf) :
    Measurable (paperGate c buf k) := by
  unfold paperGate
  by_cases h : k.val < 2*c.K/3
  · simp only [if_pos h]
    exact measurable_const.mul (paperGateFactor_lipschitz.continuous.measurable.comp hb)
  · simp only [if_neg h]
    exact measurable_const

theorem paperGate_ac (c : Clock) (k : Fin c.K) {buf : ℝ → ℝ} {S : ℝ}
    (hb : AbsolutelyContinuousOnInterval buf 0 S) :
    AbsolutelyContinuousOnInterval (paperGate c buf k) 0 S := by
  unfold paperGate
  by_cases h : k.val < 2*c.K/3
  · simp only [if_pos h]
    apply AbsolutelyContinuousOnInterval.const_mul
    rw [absolutelyContinuousOnInterval_iff] at hb ⊢
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := hb ε hε
    refine ⟨δ,hδ,fun E hE hsum => lt_of_le_of_lt ?_ (H E hE hsum)⟩
    apply Finset.sum_le_sum
    intro i _
    simpa using paperGateFactor_lipschitz.dist_le_mul (buf (E.2 i).1) (buf (E.2 i).2)
  · simp only [if_neg h]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval

theorem paperGate_deriv_bound (c : Clock) (k : Fin c.K) {buf : ℝ → ℝ} {S β : ℝ}
    (hS : 0 < S) (hβ : 0 ≤ β) (hb : AbsolutelyContinuousOnInterval buf 0 S)
    (hd : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → |deriv buf t| ≤ 4*β) :
    ∀ᵐ t : ℝ, t ∈ uIcc 0 S → |deriv (paperGate c buf k) t| ≤ gateDerivativeBound c k β := by
  by_cases hk : k.val < 2*c.K/3
  · have hb_dist (x : ℝ) (hx : x ∈ uIcc 0 S) (y : ℝ) (hy : y ∈ uIcc 0 S) :
        dist (buf x) (buf y) ≤ (4*β)*dist x y := by
      have hsub : uIcc y x ⊆ uIcc 0 S := uIcc_subset_uIcc hy hx
      have hi := (hb.mono hsub).integral_deriv_eq_sub
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (a := y) (b := x) (f := deriv buf) (C := 4*β) (by
          filter_upwards [hd] with t ht hm
          exact (Real.norm_eq_abs _).symm ▸ ht (hsub (uIoc_subset_uIcc hm)))
      simpa only [hi,Real.norm_eq_abs,Real.dist_eq] using hh
    let C : ℝ≥0 := ⟨3*β, by positivity⟩
    have hl : LipschitzOnWith C (paperGate c buf k) (uIcc 0 S) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have h1 := paperGateFactor_lipschitz.dist_le_mul (buf x) (buf y)
      simp only [NNReal.coe_one, one_mul] at h1
      have h2 := h1.trans (hb_dist x hx y hy)
      simp only [paperGate, if_pos hk]
      change dist ((3/4)*paperGateFactor (buf x)) ((3/4)*paperGateFactor (buf y)) ≤
        (3*β)*dist x y
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)]
      rw [Real.dist_eq] at h2
      linarith
    filter_upwards [volume.ae_ne (0:ℝ), volume.ae_ne S] with t ht₀ htS ht
    have ht' := uIcc_of_le hS.le ▸ ht
    have hN : uIcc 0 S ∈ nhds t := by
      rw [uIcc_of_le hS.le]
      exact Icc_mem_nhds (lt_of_le_of_ne ht'.1 (Ne.symm ht₀)) (lt_of_le_of_ne ht'.2 htS)
    have hh : ‖deriv (paperGate c buf k) t‖ ≤ (C : ℝ) :=
      norm_deriv_le_of_lipschitzOn hN hl
    rw [Real.norm_eq_abs] at hh
    rw [gateDerivativeBound, if_pos hk]
    calc |deriv (paperGate c buf k) t| ≤ (C:ℝ) := hh
         _ = 3*β := rfl
  · have he : paperGate c buf k = fun _ => paperTailGate c k := by
      funext t
      simp [paperGate,hk]
    rw [he]
    simp [gateDerivativeBound,hk]

end
end Feedback
