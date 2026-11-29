import OccTraceClockEnergy
import OccTracePure
import OccTraceQ

/-! The four auxiliary bounds for the realized backward row history. -/
noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen

variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Minimax and pure-column failures constrain the very same array used
in the backward primary recursion. The initial value of the row history
is the actual initial state of branch zero. -/
theorem clock_side_bounds (hs : 0 < s) (hs' : s ≤ 1/5)
    (y : Fin n → ℝ) (hy : isRowMix y) (hmin : ∀ i, rowPay y (z.R i) ≤ value)
    (t : ℕ) (ht : t < c.T) (hafter : SlowWarmup.P c ≤ t)
    (hpure : ∀ v < c.T, ∀ j, colPay z.R (q z v) j + colPay z.C (q z v) j ≤ 2-ell s)
    (htrack : ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) a - (rowPay z.anchor a/4 +
        (3/4)*W c (fun n => rowPay (pastQ z (z.branch 0 0) t n) a) d)| ≤ 1/1000000000) :
    M c (pastDelta z t) 0 ≤ 1/4-ell s+M c (pastB z t) 0 ∧
    ell s*M c (pastEta z t) 0 ≤ (1-s)*M c (pastDelta z t) 0 + 1/100000000 ∧
    0 ≤ stageQ c z (z.branch 0 0) t 33 ∧
    stageQ c z (z.branch 0 0) t 1 ≤
      1-ell s+4*(M c (pastEta z t) 0+1/1000000000)/3+1/10000 := by
  let init := z.branch 0 0
  have hinit : isRowMix init := z.branchMix 0 c.K_pos 0
  have hs2 : s ≤ 1/2 := by linarith
  have hell : ell s ≤ 1/4 := by
    apply (div_le_iff₀ (show 0 < 1-s by linarith)).mpr
    linarith
  refine ⟨mean_pastDelta_le z (M c) (M_average c) t hell 0,
    clock_security c z init hinit hs hs2 y hy hmin t ht hafter (M_average c) (W_average c) htrack,
    stageQ_nonneg c z init hinit hs hs2 t 33, ?_⟩
  have hc (d : ℕ) : colPay z.C (pastX z t d) (pastBest z t d) ≤
      colPay z.C z.anchor (pastBest z t d)/4 +
      (3/4)*W c (fun e => colPay z.C (pastQ z init t e) (pastBest z t d)) d + 1/1000000000 := by
    apply (sub_le_iff_le_add').mp
    exact (abs_le.mp (htrack (fun i => z.C i (pastBest z t d)) (fun i => z.Cunit i _) d)).2
  have h := delayed_pure_upper z init hinit c.K_pos hs hs2 t ht (M c) (W c)
    (M_average c) (W_average c) (1/1000000000) hpure hc
  have hbad : M c (W c (invalid t)) 0 ≤ 1/(10:ℝ)^14 := by
    rw [invalid_eq_boundary]
    simpa only [Function.iterate_one] using
      (OccBoundary.outer_iterate_invalid_le (k:=1) hafter (by decide))
  change stageQ c z init t 1 ≤ _ at h
  linarith only [h,hbad]

end Feedback.OccTrace
