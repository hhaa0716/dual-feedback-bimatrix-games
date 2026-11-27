import Feedback.ApproximateRun
import Feedback.RobustExclusion

/-! The executable, inexact-LP algorithm consumes the very same cube
inequality as the exact mathematical algorithm. -/
namespace Feedback.ApproximateRun
open AlgorithmExit RationalGateOutput WeightedTest

theorem exclusion_of_cube (cube : ∀ z : CubeCover.Point, CubeCover.InsideCube z →
    Cube.finalObjective z.z z.u z.v ≤ -1/1000000) : ExcludeAtInner := by
  unfold ExcludeAtInner
  rw [inner_eq_slack]
  exact RobustExclusion.exclude_of_cube cube

/-- Given the outer cube inequality, the concrete rational finite search
returns strategies whose two real regrets are at most 39703/200000. -/
theorem all_games_of_cube (cube : ∀ z : CubeCover.Point, CubeCover.InsideCube z →
    Cube.finalObjective z.z z.u z.v ≤ -1/1000000)
    {m n : ℕ} [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    ∃ (x : Fin m → ℚ) (y : Fin n → ℚ), solve ⟨R,C,hR,hC⟩ = some (x,y) ∧
      eqm (39703/200000) R C x y ∧ rowRegret (table R) (lit x) (lit y) ≤ (39703/200000 : ℝ) ∧
      colRegret (table C) (lit x) (lit y) ≤ (39703/200000 : ℝ) :=
  all_games (exclusion_of_cube cube) ⟨R,C,hR,hC⟩

#print axioms all_games_of_cube

end Feedback.ApproximateRun
