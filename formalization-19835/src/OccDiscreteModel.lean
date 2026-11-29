import Feedback35.GameBridge
import Feedback35.SlowWarmup
import OccTraceBackward
import OccKernelPhysical

namespace Feedback.OccActual35
open OccTrace MatrixRun

/-- Local raw-slope excess measured with the actual tail branch weights. -/
def DiscreteExcess : Prop :=
  ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (value : ℝ)
    (run : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h
      (3967/20000) value) (second : ReferenceOutputs Clock.long run),
    3967/20000 < value → ReferenceFails Clock.long run second →
    Update35Game.HasSecurityOpponent run → Update35Game.CommonInitial run →
    ∀ i : ℕ, i < Clock.long.T → SlowWarmup.P Clock.long ≤ i →
      (164:ℝ)/10000 < OccKernel.M Clock.long (pastB run i) 0

end Feedback.OccActual35
