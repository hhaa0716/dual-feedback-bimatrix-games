import Feedback.DecouplingRowPhysical
import Feedback.DecouplingColumnE2
import Feedback.RawConvolutionBridge

/-! The two signed physical kernels act on the same later selected column. -/
noncomputable section
namespace Feedback.MatrixRun
open Decoupling DecouplingColumn

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def observedRawKernelScore (pick : ℝ → Fin n) (t v : ℝ) : ℝ :=
  let a := heldSlope c z
  let g := paperGate c (paperBranch c z (paperBuffer c))
  let X := payoffScale s * heldRowSignal c z (fun i => z.R i (pick t)) v
  let Y := payoffScale s * heldRowSignal c z (fun i => z.C i (pick t)) v
  rawRowKernel c z t v * X + rawKernel c.K (timeMean c.S a) a g t v * Y

end Feedback.MatrixRun
