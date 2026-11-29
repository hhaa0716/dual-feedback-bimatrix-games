import Feedback.SourceMass

/-! A time-domain proof of the forward/backward tracking estimate. Periodic
auxiliary filters remove endpoint terms from the energy identity. The general
forcing need only be interval-integrable; its derivative is never used. -/
open MeasureTheory Set
open scoped Interval BigOperators

namespace Feedback.Bidirectional
noncomputable section

/-- The physical future-directed convolution has zero terminal mass. -/
def backward (α S : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in t..S, impulse α t u * a u

private theorem periodic_pairing {f y : ℝ → ℝ} {S : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 S) (hend : f S = f 0)
    (hd : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → deriv f t = y t) :
    (∫ t in (0:ℝ)..S, f t * y t) = 0 := by
  have h := hf.integral_mul_deriv_eq_deriv_mul hf
  rw [hend] at h
  have heq : (∫ t in (0:ℝ)..S, deriv f t * f t) =
      ∫ t in (0:ℝ)..S, f t * deriv f t :=
    intervalIntegral.integral_congr (fun t _ => mul_comm _ _)
  rw [heq] at h
  calc
    _ = ∫ t in (0:ℝ)..S, f t * deriv f t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with t ht hm
      rw [ht (uIoc_subset_uIcc hm)]
    _ = 0 := by linarith

/-- At adjacent rates α and α/64 the squared lag costs at most 63/13
times the loss of forward-filter energy. This difference telescopes over scales. -/
theorem adjacent_periodic_energy {a A B C : ℝ → ℝ} {α S : ℝ} (hα : 0 < α) (hS : 0 ≤ S)
    (hA : AbsolutelyContinuousOnInterval A 0 S) (hB : AbsolutelyContinuousOnInterval B 0 S)
    (hC : AbsolutelyContinuousOnInterval C 0 S)
    (dA : AEFollows a A α 0 S) (dB : AEFollows a B (-α) 0 S)
    (dC : AEFollows a C (α / 64) 0 S)
    (eA : A S = A 0) (eB : B S = B 0) (eC : C S = C 0) :
    (∫ t in (0:ℝ)..S, (B t - A t)^2) ≤
      (63/13:ℝ) * ((∫ t in (0:ℝ)..S, (A t)^2) - ∫ t in (0:ℝ)..S, (C t)^2) := by
  let d := fun t => B t - A t
  let e := fun t => A t - C t
  let f := fun t => d t + (128/63:ℝ) * e t
  let g := fun t => A t - 64 * C t
  have fAC : AbsolutelyContinuousOnInterval f 0 S :=
    (hB.sub hA).add ((hA.sub hC).const_mul (128/63))
  have gAC : AbsolutelyContinuousOnInterval g 0 S :=
    hA.sub (hC.const_mul 64)
  have fd : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → deriv f t = α * (d t - (2/63:ℝ) * e t) := by
    filter_upwards [hA.ae_differentiableAt, hB.ae_differentiableAt,
      hC.ae_differentiableAt,dA,dB,dC] with t ha hb hc da db dc ht
    have der := ((hb ht).hasDerivAt.sub (ha ht).hasDerivAt).add
      (((ha ht).hasDerivAt.sub (hc ht).hasDerivAt).const_mul (128/63:ℝ))
    change deriv ((B-A) + (fun t => (128/63:ℝ) * (A-C) t)) t = _
    rw [der.deriv, da ht, db ht, dc ht]
    dsimp [d,e]
    ring
  have gd : ∀ᵐ t : ℝ, t ∈ uIcc 0 S → deriv g t = -α * e t := by
    filter_upwards [hA.ae_differentiableAt, hC.ae_differentiableAt,dA,dC]
      with t ha hc da dc ht
    have der := (ha ht).hasDerivAt.sub ((hc ht).hasDerivAt.const_mul 64)
    change deriv (A - (fun t => (64:ℝ) * C t)) t = _
    rw [der.deriv, da ht, dc ht]
    dsimp [e]
    ring
  have ef := periodic_pairing fAC (by simp [f,d,e,eA,eB,eC]) fd
  have eg := periodic_pairing gAC (by simp [g,eA,eC]) gd
  have izf : (∫ t in (0:ℝ)..S, f t * (d t - (2/63:ℝ) * e t)) = 0 := by
    have aux : α * (∫ t in (0:ℝ)..S, f t * (d t - 2 / 63 * e t)) = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      apply Eq.trans _ ef
      exact intervalIntegral.integral_congr fun t _ => by ring
    exact (mul_eq_zero.mp aux).resolve_left hα.ne'
  have izg : (∫ t in (0:ℝ)..S, g t * e t) = 0 := by
    have aux : (-α) * (∫ t in (0:ℝ)..S, g t * e t) = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      apply Eq.trans _ eg
      exact intervalIntegral.integral_congr fun t _ => by ring
    exact (mul_eq_zero.mp aux).resolve_left (neg_ne_zero.mpr hα.ne')
  have cA := hA.continuousOn
  have cB := hB.continuousOn
  have cC := hC.continuousOn
  have cd : ContinuousOn d (uIcc 0 S) := cB.sub cA
  have ce : ContinuousOn e (uIcc 0 S) := cA.sub cC
  have hf := (fAC.continuousOn.mul (cd.sub ((continuousOn_const (c := (2/63:ℝ))).mul ce))).intervalIntegrable (μ := volume)
  have hg := (gAC.continuousOn.mul ce).intervalIntegrable (μ := volume)
  have hU := (cA.pow 2).intervalIntegrable (μ := volume)
  have hV := (cC.pow 2).intervalIntegrable (μ := volume)
  change IntervalIntegrable (fun t => f t * (d t - 2/63*e t)) volume 0 S at hf
  change IntervalIntegrable (fun t => g t * e t) volume 0 S at hg
  change IntervalIntegrable (fun t => A t ^ 2) volume 0 S at hU
  change IntervalIntegrable (fun t => C t ^ 2) volume 0 S at hV
  calc
    _ ≤ ∫ t in (0:ℝ)..S, ((63/13:ℝ) * (A t^2 - C t^2) +
        2 * (f t * (d t - 2/63 * e t))) + (2/13:ℝ) * (g t * e t) := by
      apply intervalIntegral.integral_mono_on hS (cd.pow 2).intervalIntegrable
        ((((hU.sub hV).const_mul _).add (hf.const_mul _)).add (hg.const_mul _))
      intro t _
      dsimp [f,g,d,e]
      nlinarith [sq_nonneg ((B t-A t) + 2*(A t-C t)), sq_nonneg (A t-C t)]
    _ = _ := by
      rw [intervalIntegral.integral_add (((hU.sub hV).const_mul (63/13)).add (hf.const_mul 2))
          (hg.const_mul (2/13)), intervalIntegral.integral_add ((hU.sub hV).const_mul (63/13))
          (hf.const_mul 2), intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hU hV,
          intervalIntegral.integral_const_mul, izf, intervalIntegral.integral_const_mul, izg]
      ring

 



private theorem cost_at_scale {S b : ℝ} {D : ℝ → ℝ}
    (hS : 0 ≤ S) (hc : ContinuousOn D (uIcc 0 S)) :
    2*b*(∫ t in (0:ℝ)..S, |D t|) ≤ S * b^2 + ∫ t in (0:ℝ)..S, D t^2 := by
  have hi : IntervalIntegrable (fun t => D t ^ 2) volume 0 S := (hc.pow 2).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ t in (0:ℝ)..S, b^2 + (D t)^2 := by
      apply intervalIntegral.integral_mono_on hS (hc.abs.intervalIntegrable.const_mul _)
        (IntervalIntegrable.add intervalIntegrable_const hi)
      intro t _
      nlinarith [sq_nonneg (|D t|-b), sq_abs (D t)]
    _ = _ := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := b^2)) hi,
        intervalIntegral.integral_const]
      simp

private theorem rate_boundary (K : ℕ) (hK : 3 ≤ K) :
    (∑ k ∈ Finset.range K, 8 / (1/64:ℝ)^k) ≤ 4 * K * (64:ℝ)^(K-1) := by
  have h (n : ℕ) : (∑ k ∈ Finset.range (n+1), (64:ℝ)^k) ≤ 3/2 * (64:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [show (0:ℝ) ≤ 64^n by positivity]
  have heq (k : ℕ) : 8 / (1/64:ℝ)^k = 8 * (64:ℝ)^k := by simp [div_eq_mul_inv]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  obtain ⟨n, rfl⟩ : ∃ n, K = n+1 := ⟨K-1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  nlinarith [h n, mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) (show (0:ℝ) ≤ 64^n by positivity)]

/-- Telescope the periodic energy bounds and charge the initial and terminal
exponential transients at their individual rates. -/
theorem sum_tracking {a : ℝ → ℝ} {S μ : ℝ} (hS : 0 < S) (K : ℕ) (hK : 3 ≤ K)
    (A B : ℕ → ℝ → ℝ)
    (hA : ∀ k, AbsolutelyContinuousOnInterval (A k) 0 S)
    (hB : ∀ k, AbsolutelyContinuousOnInterval (B k) 0 S)
    (dA : ∀ k, AEFollows a (A k) ((1/64:ℝ)^k) 0 S)
    (dB : ∀ k, AEFollows a (B k) (-((1/64:ℝ)^k)) 0 S)
    (eA : ∀ k, A k S = A k 0) (eB : ∀ k, B k S = B k 0)
    (hAr : ∀ t ∈ uIcc 0 S, A 0 t ∈ Icc 0 4)
    (edge : ∀ k, (∫ t in (0:ℝ)..S, |backward ((1/64:ℝ)^k) S a t -
      expFilter ((1/64:ℝ)^k) μ a t|) ≤ (∫ t in (0:ℝ)..S, |B k t-A k t|) + 8/(1/64:ℝ)^k) :
    (∑ k ∈ Finset.range K, (∫ t in (0:ℝ)..S, |backward ((1/64:ℝ)^k) S a t -
      expFilter ((1/64:ℝ)^k) μ a t|)) / (K * S) ≤
      9 / Real.sqrt K + 4 * (64:ℝ)^(K-1) / S := by
  let energy (k : ℕ) := ∫ t in (0:ℝ)..S, (A k t)^2
  let sqLag (k : ℕ) := ∫ t in (0:ℝ)..S, (B k t - A k t)^2
  let lag (k : ℕ) := ∫ t in (0:ℝ)..S, |B k t - A k t|
  have step (k : ℕ) : sqLag k ≤ 63/13 * (energy k - energy (k+1)) := by
    apply adjacent_periodic_energy (by positivity) hS.le (hA k) (hB k) (hA (k+1))
      (dA k) (dB k) _ (eA k) (eB k) (eA (k+1))
    simpa only [pow_succ, div_eq_mul_inv, one_div, one_mul] using dA (k+1)
  have telesc (n : ℕ) : (∑ k ∈ Finset.range n, sqLag k) ≤ 63/13 * (energy 0 - energy n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [step n]
  have low : 0 ≤ energy K := intervalIntegral.integral_nonneg hS.le (fun _ _ => sq_nonneg _)
  have high : energy 0 ≤ 16*S := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..S, (16:ℝ) := by
        apply intervalIntegral.integral_mono_on hS.le ((hA 0).continuousOn.pow 2).intervalIntegrable
          intervalIntegrable_const
        intro t ht
        change (A 0 t)^2 ≤ 16
        have hr := hAr t (by simpa only [uIcc_of_le hS.le] using ht)
        nlinarith [mul_nonneg (show 0 ≤ 4-A 0 t by linarith [hr.2]) (show 0 ≤ 4+A 0 t by linarith [hr.1])]
      _ = _ := by simp; ring
  have sumSq : (∑ k ∈ Finset.range K, sqLag k) ≤ 80*S := by linarith [telesc K]
  have kp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  let q := Real.sqrt (K:ℝ)
  have qp : 0 < q := Real.sqrt_pos.mpr kp
  have qs : q^2 = K := Real.sq_sqrt kp.le
  let b := 9/q
  have bq : b*q=9 := div_mul_cancel₀ _ qp.ne'
  have point (k : ℕ) : 2*b*lag k ≤ S*b^2 + sqLag k :=
    cost_at_scale hS.le ((hB k).continuousOn.sub (hA k).continuousOn)
  have sumlag := Finset.sum_le_sum (s := Finset.range K) (fun k _ => point k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at sumlag
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sumlag
  have ks : (K:ℝ)*b^2=81 := by rw [← qs, ← mul_pow]; nlinarith
  have hsum : (∑ k ∈ Finset.range K, lag k) ≤ 9*q*S := by
    apply le_of_mul_le_mul_left (a := 2*b) _ (by dsimp [b]; positivity)
    have eq : (K:ℝ)*(S*b^2) = 81*S := by linear_combination S*ks
    have eq' : 2*b*(9*q*S) = 162*S := by linear_combination 18*S*bq
    linarith
  have raw := Finset.sum_le_sum (s := Finset.range K) (fun k _ => edge k)
  rw [Finset.sum_add_distrib] at raw
  have hbound := rate_boundary K hK
  apply (div_le_iff₀ (mul_pos kp hS)).mpr
  have efinal : (9 / q + 4 * (64:ℝ)^(K-1)/S) * ((K:ℝ)*S) =
      9*q*S + 4*K*(64:ℝ)^(K-1) := by
    field_simp [hS.ne', qp.ne']
    linear_combination 9*S*qs.symm
  change _ ≤ (9/q + _) * _
  rw [efinal]
  exact raw.trans (add_le_add hsum hbound)

end
end Feedback.Bidirectional

