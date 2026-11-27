import HostCost.HostSecurityBounds
import HostCost.HostDispatchCost

/-! Concrete preparation, both initialization oracles, endpoint comparisons
and output writing. Filter callbacks are supplied for the two orientations.
The low-branch theorem is independent of these callbacks. -/
namespace Feedback.HostInitialExecution
open HostSecurity HostExplicitInput HostOutput HostControl ApproximateEncodedOracle
open HostEndpointCost ApproximateMeter Polynomial

variable {m n : ℕ} [NeZero m] [NeZero n]

abbrev Oriented (m n : ℕ) := Frame m n → Strategy m → Run (HostOutput.Pair m n)
abbrev Flipped (m n : ℕ) := Frame m n → Strategy n → Run (HostOutput.Pair n m)

def driver (s : Source m n) (left : Oriented m n) (right : Flipped m n) :
    Driver (Frame m n) (Output m n) (Output n m) (HostOutput.Pair m n) (HostOutput.Pair n m) where
  input := prepare s
  rowSecurity _ := security s.R
  colSecurity _ := security (fun j i => s.C i j)
  rowHigh := high
  colHigh := high
  rowFilter f z := left f (row z)
  colFilter f z := right f (row z)
  finishLeft := finish
  finishRight q := finish (q.map Prod.swap)
  cross x y := pack (col y,col x)

def readPair (p : HostOutput.Pair m n) : ApproximateRun.Pair m n :=
  (HostCandidateCost.decode p.1, HostCandidateCost.decode p.2)

def lowFormula {R : Type*} [Semiring R] (L k : R) : R :=
  let count := 2*L*L
  let start := 3*count*(L*(count+1)+2)^2
  let oracle := ApproximateOraclePolynomial.formula L L 52 k
  let test := 3*(upperSize L L k+32+2)^2+1
  let output := (L+L+2)*(basis L k+2)^2
  start+2*oracle+2*test+output+2

noncomputable def lowPolynomial : ℕ[X] := lowFormula X (C K)

theorem lowPolynomial_eval (x : ℕ) : lowPolynomial.eval x = lowFormula x K := by
  simp [lowPolynomial,lowFormula,ApproximateOraclePolynomial.formula,upperSize,basis,width,steps]

theorem dispatch_low (g : ApproximateRun.Game m n) (a : ApproximateLP.Certificate g.R ApproximateRun.error)
    (b : ApproximateLP.Certificate g.flip.R ApproximateRun.error)
    (ha : a.upper ≤ ApproximateGates.s) (hb : b.upper ≤ ApproximateGates.s) :
    ApproximateRun.dispatch g a b = some (b.y,a.y) := by
  simp only [ApproximateRun.dispatch,if_neg (not_lt.mpr ha),if_neg (not_lt.mpr hb)]

end Feedback.HostInitialExecution
