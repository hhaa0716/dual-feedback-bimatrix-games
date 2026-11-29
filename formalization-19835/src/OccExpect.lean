import OccExpectBase
import OccKernelPhysical

/-! Bounded-signal expectation laws for the actual clock and its normalized
slow-tail measure, including signed linearity and monotonicity. -/

noncomputable section
namespace Feedback.OccKernel
open OccFrozen

theorem G_average (c : Clock) (i : Fin c.K) : IsAverage (G c i) := by
  let p := rate c.h i.val
  have hp : 0 < p := rate_pos c.h_pos _
  have hp' : p ≤ 1 := rate_le_one c.h_pos c.h_le_one _
  exact lag_average (fun d => mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp') d))
    (weight_hasSum hp hp')

theorem W_average (c : Clock) : IsAverage (W c) := by
  let : NeZero c.K := ⟨c.K_pos.ne'⟩
  exact uniform_average (G c) (G_average c)

theorem M_average (c : Clock) : IsAverage (M c) :=
  weighted_average (G c) (G_average c) (Occ35.tailMass c)
    (Occ35.tailMass_nonneg c) (Occ35.tailMass_sum c)

end Feedback.OccKernel
