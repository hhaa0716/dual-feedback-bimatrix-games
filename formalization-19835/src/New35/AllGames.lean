import Feedback35.FullInput
import New35.PaperStatement

/-! Entrypoint for the actual exact-LP output at the new target. -/
namespace Feedback.New35

theorem all_games {m n : ℕ} [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    Result R C :=
  result_of_certified R C (Update35.full_input R C hR hC)

#print Result
#print axioms all_games
end Feedback.New35
