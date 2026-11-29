import OccTraceSecurity
import OccBoundary

/-! Error accounting for signed minimax energy on the actual clock. -/
noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen

theorem invalid_eq_boundary (t : ℕ) : invalid t = OccBoundary.invalid t := rfl

theorem clock_energy_error (c : Clock) :
    (1/1000000000 : ℝ) + 3/4*errUnit c + 2*(1/(10:ℝ)^14) ≤ 1/100000000 := by
  cases c <;> norm_num [errUnit, Clock.K]

variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem clock_security (init : Fin m → ℝ) (hinit : isRowMix init)
    (hs : 0 < s) (hs' : s ≤ 1/2)
    (y : Fin n → ℝ) (hy : isRowMix y) (hmin : ∀ i, rowPay y (z.R i) ≤ value)
    (t : ℕ) (ht : t < c.T) (hafter : SlowWarmup.P c ≤ t)
    (hM : IsAverage (M c)) (hW : IsAverage (W c))
    (htrack : ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) a - (rowPay z.anchor a/4 +
        (3/4)*W c (fun n => rowPay (pastQ z init t n) a) d)| ≤ 1/1000000000) :
    ell s*M c (pastEta z t) 0 ≤ (1-s)*M c (pastDelta z t) 0 + 1/100000000 := by
  have hdom (f : Signal) (hf : UnitSignal f) :
      M c (W c f) 0 ≤ (1+1/6)*M c f 0 + errUnit c := by
    simpa only [Function.iterate_one,Nat.cast_one,one_mul] using tail_iterate_le c f hf 1 0
  have h := mean_past_energy z init hinit c.K_pos hs hs' y hy hmin t ht (M c) (W c)
    hM hW (1/1000000000) (errUnit c) htrack hdom
  rw [invalid_eq_boundary] at h
  have hbad : M c (OccBoundary.invalid t) 0 ≤ 1/(10:ℝ)^14 := by
    simpa only [Function.iterate_zero_apply] using
      (OccBoundary.outer_iterate_invalid_le (k:=0) hafter (by decide))
  linarith only [h,hbad,clock_energy_error c]

end Feedback.OccTrace
