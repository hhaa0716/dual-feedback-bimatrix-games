import Feedback.SourceMass

/-! Periodic endpoints for a finite interval. The two filters solve the same ODE
with opposite signed rates. Comparing them to the finite-window kernels costs
only the integral of their two boundary exponentials. -/

open MeasureTheory Set
open scoped Interval

namespace Feedback
noncomputable section

private theorem source_mass_zero (α t : ℝ) :
    (∫ v in (0:ℝ)..t, impulse α v t) = 1 - Real.exp (-α*t) := by
  have rev := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t) (impulse α 0) t
  simp only [sub_self, sub_zero] at rev
  simpa only [impulse, sub_zero] using rev.trans (impulse_mass α 0 t)

private theorem weighted_integral_range {k a : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hk : Continuous k) (hk0 : ∀ t, 0 ≤ k t) (ha : ∀ t, a t ∈ Icc 0 4)
    (hi : IntervalIntegrable a volume x y) :
    (∫ t in x..y, k t * a t) ∈ Icc 0 ((∫ t in x..y, k t) * 4) := by
  constructor
  · exact intervalIntegral.integral_nonneg hxy fun t _ => mul_nonneg (hk0 t) (ha t).1
  · rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on hxy (hi.continuousOn_mul hk.continuousOn)
      ((hk.intervalIntegrable x y).mul_const (4:ℝ))
      (fun t _ => mul_le_mul_of_nonneg_left (ha t).2 (hk0 t))

/-- Periodic forward and backward branches exist for a bounded integrable forcing.
Together, their initialization cost relative to the two finite-window branches
is at most eight divided by the rate in unnormalized time. -/
theorem periodicFilter_pair {a : ℝ → ℝ} {α S μ : ℝ}
    (hα : 0 < α) (hS : 0 < S) (hμ : μ ∈ Icc 0 4)
    (ha : ∀ t, a t ∈ Icc 0 4) (hi : ∀ l r, IntervalIntegrable a volume l r) :
    ∃ A B : ℝ → ℝ, AbsolutelyContinuousOnInterval A 0 S ∧
      AbsolutelyContinuousOnInterval B 0 S ∧ AEFollows a A α 0 S ∧
      AEFollows a B (-α) 0 S ∧ A S = A 0 ∧ B S = B 0 ∧
      (∀ t ∈ uIcc 0 S, A t ∈ Icc 0 4) ∧
      (∫ t in (0:ℝ)..S, |(∫ u in t..S, impulse α t u * a u) - expFilter α μ a t|) ≤
      (∫ t in (0:ℝ)..S, |B t - A t|) + 8/α := by
  let E := Real.exp (-α*S)
  let F (t : ℝ) := ∫ v in (0:ℝ)..t, impulse α v t * a v
  let G (t : ℝ) := ∫ v in t..S, impulse α t v * a v
  let x := F S / (1-E)
  let y := G 0 / (1-E)
  let A := expFilter α x a
  let B := expFilter (-α) y a
  have hden : 0 < 1-E := sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) hS))
  have xfix : x * (1-E) = F S := div_mul_cancel₀ _ hden.ne'
  have yfix : y * (1-E) = G 0 := div_mul_cancel₀ _ hden.ne'
  have hpos (v t : ℝ) : 0 ≤ impulse α v t := mul_nonneg hα.le (Real.exp_pos _).le
  have Fr {t : ℝ} (ht : 0 ≤ t) : F t ∈ Icc 0 ((1-Real.exp (-α*t))*4) := by
    rw [← source_mass_zero]
    exact weighted_integral_range ht (by unfold impulse; fun_prop) (fun v => hpos v t) ha (hi 0 t)
  have Gr : G 0 ∈ Icc 0 ((1-E)*4) := by
    unfold E
    rw [show -α*S = -α*(S-0) by ring, ← impulse_mass]
    exact weighted_integral_range hS.le (by unfold impulse; fun_prop) (hpos 0) ha (hi 0 S)
  have hx : x ∈ Icc 0 4 := ⟨div_nonneg (Fr hS.le).1 hden.le,
    (div_le_iff₀ hden).mpr (by simpa only [E, mul_comm] using (Fr hS.le).2)⟩
  have hy : y ∈ Icc 0 4 := ⟨div_nonneg Gr.1 hden.le,
    (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using Gr.2)⟩
  have Af (b t : ℝ) : expFilter α b a t = Real.exp (-α*t)*b + F t := by
    rw [← filterConvolution_eq_expFilter]
    rfl
  have Bf (t : ℝ) : B t = Real.exp (-α*(S-t))*y + G t := by
    let k (v : ℝ) := impulse α 0 v * a v
    have cut := intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := t) (c := S)
      (f := k) ((hi 0 t).continuousOn_mul (by unfold impulse; fun_prop))
      ((hi t S).continuousOn_mul (by unfold impulse; fun_prop))
    have past : (∫ v in (0:ℝ)..t, ((-α)*Real.exp ((-α)*v))*a v) = -(∫ v in (0:ℝ)..t, k v) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun v _ => by simp [k, impulse]
    have future : G t = Real.exp (α*t)*(∫ v in t..S, k v) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only [k, impulse]
      rw [sub_zero, show -α*(v-t) = α*t+(-α*v) by ring, Real.exp_add]
      ring
    change (∫ v in (0:ℝ)..t, k v) + (∫ v in t..S, k v) = G 0 at cut
    have decay : Real.exp (-α*(S-t)) = Real.exp (α*t)*E := by
      rw [show -α*(S-t) = α*t + (-α*S) by ring, Real.exp_add]
    unfold B expFilter
    rw [neg_neg, past, future, decay]
    linear_combination Real.exp (α*t) * yfix - Real.exp (α*t) * cut
  have regA : AbsolutelyContinuousOnInterval A 0 S ∧ AEFollows a A α 0 S := expFilter_regular (hi 0 S)
  have regB : AbsolutelyContinuousOnInterval B 0 S ∧ AEFollows a B (-α) 0 S := expFilter_regular (hi 0 S)
  refine ⟨A, B, regA.1, regB.1, regA.2, regB.2, ?_, ?_, ?_, ?_⟩
  · change expFilter α x a S = expFilter α x a 0
    rw [Af, Af]
    simp only [F, intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, one_mul]
    change E*x + F S = x
    linarith only [xfix]
  · rw [Bf S]
    change _ = expFilter (-α) y a 0
    simp [expFilter, G]
  · intro t ht
    have hf := Fr ((uIcc_of_le hS.le ▸ ht).1)
    change expFilter α x a t ∈ Icc 0 4
    rw [Af]
    refine ⟨add_nonneg (mul_nonneg (Real.exp_pos _).le hx.1) hf.1, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos (-α*t)).le, hf.2]
  · let U (t : ℝ) := |B t - A t| + (Real.exp (-α*(S-t))*4 + Real.exp (-α*t)*4)
    have measureG : ContinuousOn G (uIcc 0 S) := by
      apply (regB.1.continuousOn.sub (g := fun t => Real.exp (-α*(S-t))*y) (by fun_prop)).congr
      intro t _
      simpa only [Pi.sub_apply] using (show G t = B t - Real.exp (-α*(S-t))*y by linarith only [Bf t])
    have hmu := (expFilter_regular (α := α) (b := μ) (hi 0 S)).1
    have hc : ContinuousOn (fun t => |G t - expFilter α μ a t|) (uIcc 0 S) := (measureG.sub hmu.continuousOn).abs
    have hu : ContinuousOn U (uIcc 0 S) := (regB.1.continuousOn.sub regA.1.continuousOn).abs.add (by fun_prop)
    have cmp := intervalIntegral.integral_mono_on (μ := volume) hS.le hc.intervalIntegrable hu.intervalIntegrable
      (fun t _ => (show |G t - expFilter α μ a t| ≤ U t by
        have dec : G t - expFilter α μ a t =
            (B t - A t) - Real.exp (-α*(S-t))*y + Real.exp (-α*t)*(x-μ) := by
          change _ = (B t - expFilter α x a t) - _ + _
          rw [Af, Af, Bf]
          ring
        have dis : |x-μ| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1,hμ.2], by linarith [hx.2,hμ.1]⟩
        rw [dec]
        calc
          _ ≤ (|B t-A t| + |Real.exp (-α*(S-t))*y|) + |Real.exp (-α*t)*(x-μ)| :=
            (abs_add_le ..).trans (add_le_add_left (abs_sub _ _) _)
          _ ≤ U t := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_nonneg hy.1]
            dsimp [U]
            linarith only [mul_le_mul_of_nonneg_left hy.2 (Real.exp_pos (-α*(S-t))).le,
              mul_le_mul_of_nonneg_left dis (Real.exp_pos (-α*t)).le]))
    have fmass : (∫ t in (0:ℝ)..S, Real.exp (-α*t)*4) ≤ 4/α := by
      apply (le_div_iff₀ hα).mpr
      rw [← intervalIntegral.integral_mul_const]
      calc
        _ = (∫ t in (0:ℝ)..S, impulse α 0 t)*4 := by
          rw [← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun t _ => by simp [impulse]; ring
        _ ≤ 4 := by rw [impulse_mass]; linarith only [(Real.exp_pos (-α*(S-0))).le]
    have bmass : (∫ t in (0:ℝ)..S, Real.exp (-α*(S-t))*4) ≤ 4/α := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := S)
          (fun v => Real.exp (-α*v)*4) S).le.trans (by simpa using fmass)
    unfold U at cmp
    have hab : IntervalIntegrable (fun t => |B t - A t|) volume 0 S :=
      (regB.1.continuousOn.sub regA.1.continuousOn).abs.intervalIntegrable
    have hbnd : IntervalIntegrable (fun t => Real.exp (-α*(S-t))*4) volume 0 S :=
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-α*(S-t))*4)).intervalIntegrable 0 S
    have hfwd : IntervalIntegrable (fun t => Real.exp (-α*t)*4) volume 0 S :=
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-α*t)*4)).intervalIntegrable 0 S
    have hboth : IntervalIntegrable (fun t => Real.exp (-α*(S-t))*4 + Real.exp (-α*t)*4)
        volume 0 S := hbnd.add hfwd
    rw [intervalIntegral.integral_add hab hboth, intervalIntegral.integral_add hbnd hfwd] at cmp
    change (∫ t in (0:ℝ)..S, |G t-expFilter α μ a t|) ≤ _
    apply cmp.trans
    apply add_le_add le_rfl
    calc
      _ ≤ 4/α + 4/α := add_le_add bmass fmass
      _ = 8/α := by ring

end
end Feedback



