import Feedback35.FiniteRestricted
import Feedback35.Cube.Certified

/-! Both regrets of the actual rational output of the two-LP algorithm. -/
noncomputable section
namespace Feedback.Update35

theorem restricted_cap : RestrictedCap := by
  exact restricted_cap_of_numeric Cube.New35.restricted_cube_upper

theorem full_input {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    PaperAlgorithm.Certified R C (3967/20000)
      (PaperAlgorithm.paperOutput R C Clock.long (3967/20000)) :=
  all_games_of_numeric_bound Cube.New35.restricted_cube_upper R C hR hC

#print axioms full_input
end Feedback.Update35
