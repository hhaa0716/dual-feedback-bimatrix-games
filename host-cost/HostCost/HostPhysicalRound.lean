import HostCost.HostRoundGrid
import HostCost.HostPhysicalScan
import HostCost.HostCandidateRepair
import HostCost.HostEndpointOracle
import HostCost.HostControl

/-! A complete round of the charged integer controller. The two oracle
calls have the same precision and read the endpoint table for their branch. -/
namespace Feedback.HostPhysicalRound
open ApproximateMeter HostEndpointCost HostGridBridge

variable {m n : ℕ} [NeZero m] [NeZero n]
set_option compiler.extract_closed false

def weight (reference : Bool) : ℚ :=
  if reference then ApproximateGates.r else ApproximateGates.p

def threshold (reference : Bool) : ℚ :=
  if reference then ApproximateGates.b + ApproximateGates.δ
  else ApproximateGates.p + ApproximateGates.δ

def kernels (c : Clock) (tab : HostClockTable.Table c) (D : ℕ)
    (R C : Fin m → Fin n → ℤ) (H : ℤ) (anchor : Strategy m) :
    HostControl.Kernels (Counts c m) (Strategy m) (Strategy n) (Table m n)
      (HostEndpointOracle.Reply m n) (Strategy m × Strategy n) where
  center := HostRoundGrid.makeCenter D anchor
  endpoint j x := endpointTable R C H x (weight j).num (weight j).den
  oracle v := HostEndpointOracle.run v (2^49)
  feedback a := HostEndpointOracle.mix a ApproximateGates.p.num ApproximateGates.p.den
  gate j a := HostEndpointOracle.gate a (threshold j)
  column := HostEndpointOracle.column
  pureScan := HostPhysicalScan.run R C H
  repair := HostCandidateCost.repair R C H ApproximateGates.s.num ApproximateGates.s.den
  update := HostRoundGrid.carry tab D

end Feedback.HostPhysicalRound
