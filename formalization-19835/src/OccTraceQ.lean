import OccTraceBackward
import OccExpect

/-! At each outer lag we freeze the column that maximized the actual center
payoff there. Every inner filter evaluates the same column of the bounded
matrix `z.R`.  In particular all terms of the finite recurrence are in
`[0,1]`, including the last term where the recurrence is stopped. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen

variable {m n K T D : ℕ} {h s value : ℝ}
variable (z : MatrixRun m n K T D h s value)

def qRsignal (init : Fin m → ℝ) (t : ℕ) (p : Fin n × ℕ) : ℝ :=
  colPay z.R (pastQ z init t p.2) p.1

theorem qRsignal_range (init : Fin m → ℝ) (hinit : isRowMix init)
    (hs : 0 < s) (hs' : s ≤ 1/2) (t : ℕ) (p : Fin n × ℕ) :
    0 ≤ qRsignal z init t p ∧ qRsignal z init t p ≤ 1 :=
  rowPay_bounds _ _ (pastQ_mix z init hinit hs hs' t p.2) (fun i => z.Runit i p.1)

theorem delayed_qRsignal_range (init : Fin m → ℝ) (hinit : isRowMix init)
    (hs : 0 < s) (hs' : s ≤ 1/2) (t k : ℕ) (M W : LagKernel)
    (hM : IsAverage M) (hW : IsAverage W) (d : ℕ) :
    0 ≤ delayed M W (pastBest z t) k (qRsignal z init t) d ∧
      delayed M W (pastBest z t) k (qRsignal z init t) d ≤ 1 := by
  have hQ := qRsignal_range z init hinit hs hs' t
  have hav := delayed_average M W hM hW (pastBest z t) k
  constructor
  · simpa only [hav.const] using
      hav.mono (b_const 0) (b_unit hQ) (fun p => (hQ p).1) d
  · simpa only [hav.const] using
      hav.mono (b_unit hQ) (b_const 1) (fun p => (hQ p).2) d

def stageQ (c : Clock) (z : MatrixRun m n K T D h s value)
    (init : Fin m → ℝ) (t k : ℕ) : ℝ :=
  delayed (M c) (W c) (pastBest z t) k (qRsignal z init t) 0

theorem stageQ_range (c : Clock) (z : MatrixRun m n K T D h s value)
    (init : Fin m → ℝ) (hinit : isRowMix init) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t k : ℕ) : 0 ≤ stageQ c z init t k ∧ stageQ c z init t k ≤ 1 :=
  delayed_qRsignal_range z init hinit hs hs' t k (M c) (W c) (M_average c) (W_average c) 0

theorem stageQ_nonneg (c : Clock) (z : MatrixRun m n K T D h s value)
    (init : Fin m → ℝ) (hinit : isRowMix init) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t k : ℕ) : 0 ≤ stageQ c z init t k :=
  (stageQ_range c z init hinit hs hs' t k).1

end Feedback.OccTrace
