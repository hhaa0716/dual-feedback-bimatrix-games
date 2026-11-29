import OccPrimaryAverage
import OccTraceBackward
import OccKernel

/-! Integrating the actual first-gate lower bound over a frozen future column.
The row-security anchor gives the additive `s/4` in this estimate. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen

variable {m n K T D : ℕ} {h s value : ℝ}

theorem actual_primary_average (z : MatrixRun m n K T D h s value)
    (init : Fin m → ℝ) (hinit : isRowMix init) (hK : 0 < K)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/2) (hval : s < value) (t : ℕ) (ht : t < T)
    (k : ℕ) (M W : LagKernel) (hM : IsAverage M) (hW : IsAverage W) (ν : ℝ)
    (htrack : ∀ A : Fin m → ℝ, (∀ i, 0 ≤ A i ∧ A i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) A - (rowPay z.anchor A/4 +
        (3/4)*W (fun l => rowPay (pastQ z init t l) A) d)| ≤ ν) :
    let qR := fun p : Fin n × ℕ => colPay z.R (pastQ z init t p.2) p.1
    let Q := fun k => delayed M W (pastBest z t) k qR 0
    s/4 + ell s + 3/4*Q (k+1) -
      delayed M W (pastBest z t) k (fun p => 1-colPay z.C (pastX z t p.2) p.1) 0/4 -
      M ((W^[k]) (pastB z t)) 0 - 2*M ((W^[k]) (invalid t)) 0 - ν ≤ Q k := by
  let qR := fun p : Fin n × ℕ => colPay z.R (pastQ z init t p.2) p.1
  let dC := fun p : Fin n × ℕ => 1-colPay z.C (pastX z t p.2) p.1
  have hs₀ : 0 < s := by linarith
  have hq : Bounded qR := b_unit fun p =>
    rowPay_bounds _ _ (pastQ_mix z init hinit hs₀ hs' t p.2) (fun i => z.Runit i p.1)
  have hc : Bounded dC := by
    apply b_unit
    intro p
    have hh : 0 ≤ colPay z.C (pastX z t p.2) p.1 ∧ colPay z.C (pastX z t p.2) p.1 ≤ 1 :=
      rowPay_bounds _ _ (pastX_mix z hK t p.2) (fun i => z.Cunit i p.1)
    dsimp only [dC]
    constructor <;> linarith only [hh.1, hh.2]
  have hb : Bounded (pastB z t) := ⟨4,fun d => by
    rw [abs_of_nonneg (pastB_nonneg z t d)]
    exact pastB_le_four z hs hs' t d⟩
  apply primary_average M W hM hW (pastBest z t) k 0 qR dC (pastB z t) (invalid t)
    hq hc hb (b_unit (invalid_range t)) s (ell s) ν
  intro j d
  have hlow := past_row_lower z init hinit hK hs₀ hs' t ht d j
  have htrack' := (abs_le.mp (htrack (fun i => z.R i j) (fun i => z.Runit i j) d)).1
  change -ν ≤ colPay z.R (pastX z t d) j -
    (colPay z.R z.anchor j/4 + (3/4)*W (fun u => colPay z.R (pastQ z init t u) j) d) at htrack'
  have hsafe : value ≤ colPay z.R z.anchor j := z.security_cert j
  dsimp only [dC,qR]
  linarith only [hsafe,hval,hlow,htrack']

end Feedback.OccTrace
