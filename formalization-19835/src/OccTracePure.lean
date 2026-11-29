import OccTraceBackward
import OccFrozen

/-! The upper bound at the first inner lag. The selected best column is
measurable at the outer source, so it remains fixed for all inner averages. -/

noncomputable section
namespace Feedback.OccTrace
open OccFrozen

variable {m n K T D : ℕ} {h s value : ℝ}
variable (z : MatrixRun m n K T D h s value)

/-- The failed pure-column sum bound extends to the padded trajectory with
one unit of error only on the invalid lag event. -/
theorem past_payoff_sum (init : Fin m → ℝ) (hinit : isRowMix init) (hs' : s ≤ 1/2)
    (t : ℕ) (ht : t < T)
    (hsum : ∀ i < T, ∀ j, colPay z.R (q z i) j + colPay z.C (q z i) j ≤ 2-ell s)
    (d : ℕ) (j : Fin n) :
    colPay z.R (pastQ z init t d) j + colPay z.C (pastQ z init t d) j ≤
      (2-ell s) + invalid t d := by
  by_cases hd : d ≤ t
  · simpa only [pastQ,invalid,if_pos hd,add_zero] using hsum (t-d) (by omega) j
  · simp only [pastQ,invalid,if_neg hd]
    have hr : colPay z.R init j ≤ 1 := (rowPay_bounds _ _ hinit (fun i => z.Runit i j)).2
    have hc : colPay z.C init j ≤ 1 := (rowPay_bounds _ _ hinit (fun i => z.Cunit i j)).2
    linarith [ell_le_one hs']

/-- Upper bound on the row payoff on the first uniform lag after the outer
lag. The invalid-time term uses the joint law of both lags. -/
theorem delayed_pure_upper (init : Fin m → ℝ) (hinit : isRowMix init)
    (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2) (t : ℕ) (ht : t < T)
    (M W : (ℕ → ℝ) → ℕ → ℝ) (hM : IsAverage M) (hW : IsAverage W)
    (nu : ℝ)
    (hsum : ∀ i < T, ∀ j, colPay z.R (q z i) j + colPay z.C (q z i) j ≤ 2-ell s)
    (htrack : ∀ d, colPay z.C (pastX z t d) (pastBest z t d) ≤
      colPay z.C z.anchor (pastBest z t d)/4 +
      (3/4)*W (fun e => colPay z.C (pastQ z init t e) (pastBest z t d)) d + nu) :
    delayed M W (pastBest z t) 1
      (fun p : Fin n × ℕ => colPay z.R (pastQ z init t p.2) p.1) 0 ≤
      1-ell s+4*(M (pastEta z t) 0+nu)/3+M (W (invalid t)) 0 := by
  let A := delayed M W (pastBest z t) 1
  let qr := fun p : Fin n × ℕ => colPay z.R (pastQ z init t p.2) p.1
  let qc := fun p : Fin n × ℕ => colPay z.C (pastQ z init t p.2) p.1
  let bad := fun p : Fin n × ℕ => invalid t p.2
  let gy := frozen W (pastBest z t) qc
  have ha : IsAverage A := delayed_average _ _ hM hW _ _
  have br : Bounded qr := b_unit fun p =>
    rowPay_bounds _ _ (pastQ_mix z init hinit hs hs' t p.2) (fun i => z.Runit i p.1)
  have bc : Bounded qc := b_unit fun p =>
    rowPay_bounds _ _ (pastQ_mix z init hinit hs hs' t p.2) (fun i => z.Cunit i p.1)
  have bb : Bounded bad := b_unit fun p => invalid_range t p.2
  have hsumA := ha.mono (b_add br bc) (b_add (b_const (2-ell s)) bb)
    (fun p => past_payoff_sum z init hinit hs' t ht hsum p.2 p.1) 0
  rw [ha.add br bc,ha.add (b_const _) bb,ha.const] at hsumA
  have hbadeq : A bad 0 = M (W (invalid t)) 0 := by
    change delayed M W _ 1 (fun p => invalid t p.2) 0 = _
    rw [delayed_constColumn, Function.iterate_one]
  have hcyeq : A qc 0 = M gy 0 := by
    simp only [A, delayed, gy, Function.iterate_one, Function.comp_apply]
  rw [hbadeq, hcyeq] at hsumA
  have bx := b_unit (pastEta_range z hK t)
  have byc : Bounded gy := (frozen_average W hW _).bounded bc
  have hl (d : ℕ) : (1-4*nu/3) - (4/3)*pastEta z t d ≤ gy d := by
    have hloc := htrack d
    change colPay z.C (pastX z t d) (pastBest z t d) ≤
      colPay z.C z.anchor (pastBest z t d)/4 + (3/4)*gy d + nu at hloc
    have hanc : colPay z.C z.anchor (pastBest z t d) ≤ 1 :=
      (rowPay_bounds _ _ z.anchorMix (fun i => z.Cunit i (pastBest z t d))).2
    change (1-4*nu/3)-(4/3)*(1-colPay z.C (pastX z t d) (pastBest z t d)) ≤ _
    linarith
  have hav := hM.mono (b_sub (b_const (1-4*nu/3)) (b_mul (4/3) bx)) byc hl 0
  rw [hM.sub (b_const _) (b_mul (4/3) bx),hM.const,hM.smul (4/3) bx] at hav
  change A qr 0 ≤ _
  linarith

end Feedback.OccTrace
