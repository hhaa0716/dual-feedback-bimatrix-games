import HostCost.HostJointTheorem
import NativeForest.Full

/-! Joint all-input theorem using the checked native cube certificate. -/
namespace Feedback.NativeGame
open HostExplicitInput

theorem integer_game_guarantee {m n : ℕ} [NeZero m] [NeZero n]
    (s : Source m n) (hs : Admissible s) : HostJointTheorem.Guarantee s hs :=
  HostJointTheorem.of_cube Cube.NativeForest.full_cube s hs

#print axioms integer_game_guarantee
end Feedback.NativeGame
