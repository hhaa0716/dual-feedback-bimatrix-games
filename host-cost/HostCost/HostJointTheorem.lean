import HostCost.HostFullExecution
import HostCost.HostFullBudget
import Feedback.ApproximateCube

/-! The outward integer-array program, its two unreduced output strategies,
the decoded rational guarantees and the input-dependent charge refer to the
same execution. The charge is the project's operand-sensitive integer model. -/
namespace Feedback.HostJointTheorem
open HostExplicitInput HostInitialExecution HostFullExecution
open AlgorithmExit RationalGateOutput WeightedTest

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The exact fixed-width dense input is measured by its bit-string length.
The actual returned value is a pair of integer arrays with shared denominators.
Reading the arrays as rationals only interprets the raw output. -/
structure Guarantee (s : Source m n) (hs : Admissible s) : Prop where
  agrees : (run s).result.map readPair = ApproximateRun.solve (game s hs)
  returned : ∃ p : HostOutput.Pair m n, (run s).result = some p ∧
    ApproximateRun.solve (game s hs) = some (readPair p) ∧
    eqm (39703/200000) s.R s.C (readPair p).1 (readPair p).2 ∧
    rowRegret (table s.R) (lit (readPair p).1) (lit (readPair p).2) ≤ (39703/200000 : ℝ) ∧
    colRegret (table s.C) (lit (readPair p).1) (lit (readPair p).2) ≤ (39703/200000 : ℝ)
  ticks : (run s).ticks ≤ fullPolynomial.eval (GameInputSize.encode s.R s.C).length

theorem of_exclusion (exclude : ApproximateRun.ExcludeAtInner)
    (s : Source m n) (hs : Admissible s) : Guarantee s hs := by
  have agrees := run_correct s hs
  refine ⟨agrees,?_,encoded_ticks s hs⟩
  obtain ⟨x,y,hxy,he,hr,hc⟩ := ApproximateRun.all_games exclude (game s hs)
  have found := agrees.trans hxy
  cases raw : (run s).result with
  | none => simp only [raw,Option.map_none,reduceCtorEq] at found
  | some p =>
    have hpair : readPair p = (x,y) :=
      Option.some.inj (by simpa only [raw,Option.map_some] using found)
    refine ⟨p,rfl,?_,?_,?_,?_⟩
    · rw [hpair]
      exact hxy
    · rw [hpair]
      exact he
    · rw [hpair]
      exact hr
    · rw [hpair]
      exact hc

/-- Applies to every positive rectangular shape and every explicit rational
input in [0,1]. The numerical premise is independent of the input game. -/
theorem of_cube (cube : ∀ z : CubeCover.Point, CubeCover.InsideCube z →
    Cube.finalObjective z.z z.u z.v ≤ -1/1000000)
    (s : Source m n) (hs : Admissible s) : Guarantee s hs :=
  of_exclusion (ApproximateRun.exclusion_of_cube cube) s hs

#print axioms of_exclusion
#print axioms of_cube

end Feedback.HostJointTheorem


