import Feedback35.PhysicalRun
import OccContinuousFloor

/-! Change from executed integer rounds to the continuous observation
coordinate in the original corrected potential, including the terminal
physical time. -/
noncomputable section
namespace Feedback.OccActual35
open OccTrace MatrixRun

theorem occupancy_of_excess (hd : DiscreteExcess) : Update35.Occupancy := by
  intro m n _ _ value run second high failed opp common t ht
  have ht0 : 0 ≤ t := SlowWarmup.long_split_range.1.trans ht.1
  have hv := full_tail_floor hd m n value run second high failed opp common t ht
  have htEq : paperFullTail Clock.long run t = TailCoordinates.mass (ScaleIntegrals.stepProfile
      (fun k : Fin Clock.long.K => paperBranch Clock.long run k.val t)) :=
    paperFullTail_integral Clock.long run t
  change 17/64 ≤ TailCoordinates.mass (ScaleIntegrals.stepProfile
    (fun k : Fin Clock.long.K => paperBranch Clock.long run k.val (max t 0)))
  rw [max_eq_left ht0, ← htEq]
  exact hv.le

end Feedback.OccActual35
