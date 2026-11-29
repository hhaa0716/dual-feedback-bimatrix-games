import OccActualPrimary
import OccBoundary
import OccCenterPhysical
import OccTraceQ

/-! The finite backward recurrence on the row payoffs of the actual
rounded run. Its four charges come from the earlier column deficit, excess
slope, out-of-range probability and rounding of the center. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen Occupancy35

theorem clock_recurrence {m n : ℕ} {value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h target value)
    (init : Fin m → ℝ) (hinit : isRowMix init) (high : target < value)
    (t : ℕ) (ht : t < c.T) (hafter : SlowWarmup.P c ≤ t)
    (htrack : ∀ A : Fin m → ℝ, (∀ i, 0 ≤ A i ∧ A i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) A - (rowPay z.anchor A/4 +
        (3/4)*W c (fun l => rowPay (pastQ z init t l) A) d)| ≤ 1/1000000000)
    (hcap : M c (pastEta z t) 0 + 1/1000000000 ≤ deficitCap)
    (k : ℕ) (hk1 : 1 ≤ k) (hk32 : k ≤ 32) :
    target/4 + odds + 3/4*stageQ c z init t (k+1) - winnerCap k/4 -
      (1+(k:ℝ)/6)*M c (pastB z t) 0 - stepError ≤ stageQ c z init t k := by
  have hs : 99/500 ≤ target := by norm_num [target]
  have hs' : target ≤ 1/2 := by norm_num [target]
  have he : errUnit c ≤ 1/1000000000 := by
    cases c <;> norm_num [errUnit, Clock.K]
  have hC := physical_delayed_center_deficit c z init hinit
    (by norm_num [target]) hs' t k hk1 hk32 htrack hcap
  have hY := tail_iterate_le_scaled c (pastB z t) (b:=4) (by norm_num)
    (fun d => ⟨pastB_nonneg z t d, pastB_le_four z hs hs' t d⟩) k 0
  have hbad := OccBoundary.outer_iterate_invalid_le (k:=k) hafter (by omega : k ≤ 33)
  have hrow := actual_primary_average z init hinit c.K_pos hs hs' high t ht k
    (M c) (W c) (M_average c) (W_average c) (1/1000000000) htrack
  exact recurrence_with_slack hk32 he hC hY hbad hrow

end Feedback.OccTrace
