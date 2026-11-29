import Feedback35.PhysicalRun
import Feedback35.ObjectiveAgreement
import Feedback35.EarlyCap
import OccActual35

/-! After the matrix-game and trajectory arguments, the sole external input
is a numerical inequality for one explicit function of three variables. -/
noncomputable section
namespace Feedback.Update35

theorem global_cap : GlobalCap := by
  intro p hp
  unfold objective
  rw [← ObjectiveAgreement35.finalObjective_eq]
  exact Cube.New35.early_global_box p hp

def NumericBound : Prop :=
  ∀ z u v : ℝ, (1/4 ≤ z ∧ z ≤ 4) → (1/4 ≤ u ∧ u ≤ 4) →
      (17/64 ≤ v ∧ v ≤ 4) → Cube.New35.finalObjective z u v ≤ -(8/100000000)

theorem restricted_cap_of_numeric (upper : NumericBound) : RestrictedCap := by
  intro p hp hv
  unfold objective
  rw [← ObjectiveAgreement35.finalObjective_eq]
  calc
    _ ≤ -(8/100000000 : ℝ) := upper _ _ _ hp.1 hp.2.1 ⟨hv,hp.2.2.2⟩
    _ = _ := by norm_num

theorem all_games_of_numeric_bound (upper : NumericBound)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    PaperAlgorithm.Certified R C (3967/20000)
      (PaperAlgorithm.paperOutput R C Clock.long (3967/20000)) :=
  certified_of_restricted_cap global_cap (restricted_cap_of_numeric upper)
    OccActual35.occupancy R C hR hC

#print axioms all_games_of_numeric_bound
end Feedback.Update35
