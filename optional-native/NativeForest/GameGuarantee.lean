import Feedback.PhysicalConclusion
import NativeForest.Full

namespace Feedback.NativeGame

theorem game_guarantee {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    PaperAlgorithm.Certified R C AllGamesReduction.rationalTarget
      (PaperAlgorithm.paperOutput R C .long AllGamesReduction.rationalTarget) :=
  PhysicalConclusion.game_guarantee_of_cube Cube.NativeForest.full_cube R C hR hC

end Feedback.NativeGame
