import OccCenterSharp
import OccExpect
import OccKernelWinnerPhysical

/-! The numerical center-deficit estimate for the actual lag kernels. -/

noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen Occupancy35

variable {m n T D : ℕ} {h s value : ℝ}

/-- At every ancestry depth in the certificate the center's mean column
deficit is bounded by the sharp anchored occupancy cap. -/
theorem physical_delayed_center_deficit (c : Clock) (z : MatrixRun m n c.K T D h s value)
    (init : Fin m → ℝ) (hinit : isRowMix init) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t k : ℕ) (hk1 : 1 ≤ k) (hk32 : k ≤ 32) {ν : ℝ}
    (htrack : ∀ A : Fin m → ℝ, (∀ i, 0 ≤ A i ∧ A i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) A - (rowPay z.anchor A/4 +
        (3/4)*W c (fun l => rowPay (pastQ z init t l) A) d)| ≤ ν)
    (hcap : M c (pastEta z t) 0+ν ≤ deficitCap) :
    delayed (M c) (W c) (pastBest z t) k (fun p => 1-colPay z.C (pastX z t p.2) p.1) 0 ≤
      winnerCap k + ν + (3/4)*((k:ℝ)*errUnit c) := by
  exact sharp_delayed_center_of_winner z init hinit c.K_pos hs hs' t k hk1 hk32
    (M c) (W c) (M_average c) (W_average c) htrack
    (fun f hf => physical_deficit c f hf k) hcap

end Feedback.OccTrace
