import Feedback.ApproximateCube
import NativeForest.Full

namespace Feedback.NativeGame
open AlgorithmExit RationalGateOutput WeightedTest

theorem approximate_game_guarantee {m n : ℕ} [NeZero m] [NeZero n]
    (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ), ApproximateRun.solve ⟨R,C,hR,hC⟩ = some (x,y) ∧
      eqm (39703/200000) R C x y ∧
      rowRegret (table R) (lit x) (lit y) ≤ (39703/200000 : ℝ) ∧
      colRegret (table C) (lit x) (lit y) ≤ (39703/200000 : ℝ) :=
  ApproximateRun.all_games_of_cube Cube.NativeForest.full_cube R C hR hC

end Feedback.NativeGame
