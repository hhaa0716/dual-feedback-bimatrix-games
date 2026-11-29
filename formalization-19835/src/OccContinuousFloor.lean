import OccFilterKernel
import OccDiscreteModel

/-! Continuous slow-tail floor from discrete occupancy, including the
last cell of the finite trajectory. -/
noncomputable section
namespace Feedback.OccActual35
open OccTrace MatrixRun

theorem full_tail_floor (hd : DiscreteExcess) (m n : ℕ)
    [Nonempty (Fin m)] [Nonempty (Fin n)] (value : ℝ)
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h
      (3967/20000) value) (second : ReferenceOutputs Clock.long run)
    (high : 3967/20000 < value) (failed : ReferenceFails Clock.long run second)
    (opp : Update35Game.HasSecurityOpponent run) (common : Update35Game.CommonInitial run)
    (t : ℝ) (ht : t ∈ Set.Icc (SlowWarmup.split Clock.long) Clock.long.S) :
    (17:ℝ)/64 < paperFullTail Clock.long run t := by
  have ht0 : 0 ≤ t := SlowWarmup.long_split_range.1.trans ht.1
  let i := physicalIndex Clock.long t
  have hi : SlowWarmup.P Clock.long ≤ i := by
    have hh := SlowWarmup.physicalIndex_after_split ht.1
    change 2*SlowWarmup.P Clock.long + 1 ≤ i at hh
    omega
  have hB := hd m n value run second high failed opp common i
    (physicalIndex_lt Clock.long t) hi
  exact OccFilter.floor_of_kernel Clock.long run (Fin.pos_iff_nonempty.mpr inferInstance)
    high (Set.mem_Icc.mpr ⟨ht0,ht.2⟩) hB.le

end Feedback.OccActual35
