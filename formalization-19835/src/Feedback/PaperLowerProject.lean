import Feedback.PaperMoments

/-! Initialization losses in the reverse comparison. The source mass uses
the zero-initialized convolution, whereas the moment uses the initialized filter. -/
open MeasureTheory Set
open scoped Interval BigOperators

namespace Feedback
noncomputable section
private theorem decay_average {S α : ℝ} (hS : 0 < S) (hα : 0 < α) :
    timeMean S (fun t => Real.exp (-α*t)) ≤ 1/(S*α) := by
  have hi := impulse_mass α 0 S
  simp only [impulse,sub_zero,intervalIntegral.integral_const_mul] at hi
  unfold timeMean
  apply (div_le_div_iff₀ hS (mul_pos hS hα)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (show α*(∫ t in (0:ℝ)..S, Real.exp (-α*t)) ≤ 1 by
    linarith only [hi,(Real.exp_pos (-α*S)).le]) hS.le]

private theorem lower_sum_mean {K : ℕ} {S : ℝ} {f : Fin K → ℝ → ℝ}
    (hi : ∀ k, IntervalIntegrable (f k) volume 0 S) :
    timeMean S (fun t => (∑ k, f k t)/K) = (∑ k, timeMean S (f k))/K := by
  simp only [timeMean, intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (fun k _ => hi k), ← Finset.sum_div]
  ring

namespace MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem lower_project (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (q : ℝ → ℝ) (b C M : ℝ) (Y R : Fin c.K → ℝ → ℝ)
    (hY : ∀ k, Continuous (Y k)) (hR : ∀ k, IntervalIntegrable (R k) volume 0 c.S)
    (hq : ∀ t, IntervalIntegrable q volume 0 t)
    (hconv : ∀ k t, 0 ≤ t → (∫ τ in (0:ℝ)..t, impulse (paperRate k.val) τ t * q τ) =
      Y k t - b * Real.exp (-paperRate k.val*t))
    (hM : 0 ≤ M) (hw : ∀ k t, momentGate c z k t * heldSlope c z t * b ≤ M)
    (hd : ∀ k, -C ≤ timeMean c.S
      (fun t => momentGate c z k t * heldSlope c z t * Y k t - R k t)) :
    timeMean c.S (fun t => (∑ k, R k t)/c.K) - C - M*ErrorLedger.h₀ c ≤
      timeMean c.S (fun t => ∫ τ in Ioc 0 t,
        feedbackKernel (heldSlope c z) (momentGate c z) (fun k => paperRate k.val) t τ * q τ) := by
  let g := momentGate c z
  let a := heldSlope c z
  let e (k : Fin c.K) := fun t : ℝ => Real.exp (-paperRate k.val*t)
  let P (k : Fin c.K) := fun t : ℝ => g k t*a t*(Y k t - b*e k t)
  have he (k : Fin c.K) : Continuous (e k) := by unfold e; fun_prop
  have hga (k : Fin c.K) : IntervalIntegrable (fun t => g k t * a t) volume 0 c.S :=
    (heldSlope_intervalIntegrable c z hs hs' 0 c.S).continuousOn_mul
      (momentGate_continuous c z hs hs' k).continuousOn
  have hgaY (k : Fin c.K) := (hga k).mul_continuousOn (hY k).continuousOn
  have hP (k : Fin c.K) : IntervalIntegrable (P k) volume 0 c.S :=
    (hga k).mul_continuousOn ((hY k).sub (continuous_const.mul (he k))).continuousOn
  have source_eq : timeMean c.S (fun t => ∫ τ in Ioc 0 t,
      feedbackKernel a g (fun k => paperRate k.val) t τ * q τ) =
      timeMean c.S (fun t => (∑ k, P k t)/c.K) := by
    unfold timeMean
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 := (uIcc_of_le c.S_pos.le ▸ ht).1
    change (∫ τ in Ioc 0 t, feedbackKernel a g (fun k => paperRate k.val) t τ * q τ) =
      (∑ k, P k t)/c.K
    rw [← intervalIntegral.integral_of_le ht0, kernel_integral_against a g _ ht0 (hq t)]
    simp_rw [fun k => hconv k t ht0]
    rw [show a t/c.K * (∑ k, g k t*(Y k t-b*Real.exp (-paperRate k.val*t))) =
        (∑ k, a t*(g k t*(Y k t-b*Real.exp (-paperRate k.val*t))))/c.K by
      rw [← Finset.mul_sum]; ring]
    apply congrArg (fun x : ℝ => x/c.K)
    exact Finset.sum_congr rfl (fun _ _ => by dsimp only [P,e]; ring)
  have hscalar (k : Fin c.K) : timeMean c.S (R k) - (C+M*ErrorLedger.h₀ c) ≤ timeMean c.S (P k) := by
    have hei : IntervalIntegrable (e k) volume 0 c.S := (he k).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on c.S_pos.le
      ((hgaY k).sub (hei.const_mul M)) (hP k) (fun t _ => by
        change g k t * a t * Y k t - M*e k t ≤ g k t * a t * (Y k t-b*e k t)
        nlinarith only [mul_le_mul_of_nonneg_right (hw k t) (Real.exp_pos (-paperRate k.val*t)).le])
    have hlow := div_le_div_of_nonneg_right hmono c.S_pos.le
    have hdef := hd k
    have hdec : timeMean c.S (e k) ≤ ErrorLedger.h₀ c :=
      (decay_average c.S_pos (paperRate_pos k.val)).trans (paperRate_boundary c k)
    have hx := mul_le_mul_of_nonneg_left hdec hM
    change -C ≤ timeMean c.S (fun t => g k t * a t * Y k t - R k t) at hdef
    change (∫ t in (0:ℝ)..c.S, g k t * a t * Y k t - M*e k t)/c.S ≤ timeMean c.S (P k) at hlow
    unfold timeMean at hdef hx ⊢ hlow
    rw [intervalIntegral.integral_sub (hgaY k) (hR k), sub_div] at hdef
    rw [intervalIntegral.integral_sub (hgaY k) (hei.const_mul M), intervalIntegral.integral_const_mul,
      sub_div,mul_div_assoc] at hlow
    linarith only [hlow,hx,hdef]
  rw [source_eq,lower_sum_mean hR,lower_sum_mean hP]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hscalar k)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  apply (le_div_iff₀ hK).mpr
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hK.ne']
  linarith only [hsum]

end MatrixRun
end
end Feedback
