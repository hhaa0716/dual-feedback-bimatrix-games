import HostCost.HostControl
import HostCost.HostClockTable
import HostCost.HostCandidateRepair
import HostCost.HostCandidateCost
import OracleCost.ApproximateEncodedCost

/-! Resource limits of the concrete filter with a fixed precision and clock. -/
namespace Feedback.HostPhysicalRound

def oracleRate : ℕ := 6*2^49
def oracleSteps (L : ℕ) : ℕ := L*oracleRate^2
def cacheWidth (L : ℕ) : ℕ := ApproximateRoundMeter.polyWidth L L (oracleSteps L) oracleRate
def strategyWidth (L : ℕ) : ℕ := cacheWidth L + oracleSteps L
def rowWidth (L B : ℕ) : ℕ := 3*B+2+80+strategyWidth L
def endpointWidth (L B : ℕ) : ℕ := 3*rowWidth L B+1
def upperWidth (L B : ℕ) : ℕ := EncodedReadout.width L (endpointWidth L B) (cacheWidth L)+oracleSteps L

def limits (c : Clock) (m n L B d : ℕ) : HostControl.Limits where
  center := (4+m*(c.K+3))*(3*B+4)^2
  endpoint := (12*m*n+2*n+3)*(3*rowWidth L B+2)^2
  oracle := let E := endpointWidth L B
    (E+2)^2+(m+m)*n*((8*E+13)*(E+2)^2)+ApproximateEncodedOracle.oraclePolynomial L E 52 oracleRate
  feedback := (4*m+1)*(80+strategyWidth L+2)^2
  gate := 3*(upperWidth L B+256+2)^2
  pureScan := HostCandidateCost.pureCost m n (rowWidth L B) + 3*(3*rowWidth L B+80+2)^2
  repair := HostCandidateCost.repairCost m n (rowWidth L B)
  update := c.K*((6*m*m+13*m+1)*(2*HostClockTable.fixedBits c+2*d+rowWidth L B+2)^2)

end Feedback.HostPhysicalRound
