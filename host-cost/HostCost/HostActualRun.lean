import HostCost.HostInitialExecution
import HostCost.HostFilterExecution

/-! Integer-array executable for the feedback algorithm. Precision is fixed
before the input is read. Early exit, initialization orientation, grid
transitions and the final writes all belong to this single execution. -/
namespace Feedback.HostFullExecution
open HostExplicitInput HostInitialExecution HostEndpointCost HostSecurity HostOutput HostControl

set_option compiler.extract_closed false
variable {m n : ℕ} [NeZero m] [NeZero n]

def left : Oriented m n := fun f a => HostFilterExecution.run Clock.long f.R f.C f.den a

def right : Flipped m n := fun f a =>
  HostFilterExecution.run Clock.long (fun j i => f.C i j) (fun j i => f.R i j) f.den a

def run (s : Source m n) := HostControl.solve (driver s left right)

end Feedback.HostFullExecution
