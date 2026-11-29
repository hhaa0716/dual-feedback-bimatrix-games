import Feedback35.Cube.Forest.Full

namespace Feedback.Cube.New35

/-- Uniform scalar bound on every post-burn triple, including the boundary v=17/64. -/
theorem restricted_cube_upper (z u v : ℝ) (hz : 1/4 ≤ z ∧ z ≤ 4)
    (hu : 1/4 ≤ u ∧ u ≤ 4) (hv : 17/64 ≤ v ∧ v ≤ 4) :
    finalObjective z u v ≤ -(8/100000000) := by
  exact whole Forest.verified ⟨z,u,v⟩ ⟨⟨hz, hu, by constructor <;> linarith [hv.1, hv.2]⟩, hv.1⟩

end Feedback.Cube.New35
