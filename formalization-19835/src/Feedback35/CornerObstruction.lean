import Feedback35.CornerScalar
import Feedback35.CornerCheck
import Feedback.Cube.Cover

/-! The full retuned objective fails the unrestricted cube test. -/
namespace Feedback.Update35
set_option maxHeartbeats 2000000

theorem retuned_corner_eq_scalar :
    Cube.New35.finalObjective (1/4) (1/4) (1/4) = cornerScalar (3967/20000) := by
  rw [Cube.New35.CornerCheck.corner_exact, cornerScalar_eq (by norm_num) (by norm_num)]
  norm_num

theorem unrestricted_nonpositivity_impossible :
    ¬ ∀ p : CubeCover.Point, CubeCover.InsideCube p →
      Cube.New35.finalObjective p.z p.u p.v ≤ 0 := by
  intro h
  have hbox : CubeCover.InsideCube ⟨1/4,1/4,1/4⟩ := by norm_num [CubeCover.InsideCube]
  have hp : Cube.New35.finalObjective (1/4) (1/4) (1/4) ≤ 0 :=
    h (⟨1/4,1/4,1/4⟩ : CubeCover.Point) hbox
  exact (not_le_of_gt Cube.New35.CornerCheck.corner_positive) hp

#print axioms unrestricted_nonpositivity_impossible
end Feedback.Update35
