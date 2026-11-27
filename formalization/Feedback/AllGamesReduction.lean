import Feedback.PaperAlgorithm
import Feedback.ActualReference
import Feedback.PhysicalShared

/-! Interface between a concrete failed-filter contradiction and the actual
finite rational algorithm, including the role switch at initialization. -/
noncomputable section
namespace Feedback.AllGamesReduction
open FilterAlgorithm WeightedTest RationalStage RationalGateOutput PaperAlgorithm

abbrev target : ℝ := 39703/200000
abbrev rationalTarget : ℚ := 39703/200000

/-- Every object here is a trajectory on a pair of bounded payoff matrices.
The second family consists of the reference LP optimizers at its own feedback. -/
def ExcludeRun : Prop :=
  ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (value : ℝ)
    (z : MatrixRun m n Clock.long.K Clock.long.T (Clock.long.D m) Clock.long.h target value)
    (second : MatrixRun.ReferenceOutputs Clock.long z),
    target < value → MatrixRun.ReferenceFails Clock.long z second → False

theorem has_pass_of_exclusion (exclude : ExcludeRun)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (R C : Fin m → Fin n → ℝ) (solve : Selector R C)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (anchor : Fin m → ℝ) (value : ℝ) (ha : isRowMix anchor) (hv : target < value)
    (security : ∀ j, value ≤ base R anchor j) :
    ∃ t < Clock.long.T, Pass R C solve Clock.long target anchor t := by
  by_contra hn
  have hfail (t : ℕ) (ht : t < Clock.long.T) : ¬ Pass R C solve Clock.long target anchor t :=
    fun hp => hn ⟨t,ht,hp⟩
  have hm : 0 < m := (Fin.pos_iff_nonempty).mpr inferInstance
  have hs : 0 < target := by norm_num [target]
  have hh : target ≤ 1/2 := by norm_num [target]
  let z := failedRun R C solve Clock.long target anchor hm hs hh value hR hC ha security hfail
  let second : MatrixRun.ReferenceOutputs Clock.long z := referenceAt R C solve Clock.long target anchor
  exact exclude m n value z second hv
    (failedRun_referenceOutputs R C solve Clock.long target anchor hm hs hh value hR hC ha security hfail)

private theorem oriented (exclude : ExcludeRun)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    NoHighFailure R C Clock.long rationalTarget := by
  intro a v ha hv safe hfail
  have castTarget : (rationalTarget : ℝ) = target := by norm_num [target,rationalTarget]
  rw [castTarget] at hv hfail
  obtain ⟨t,ht,hp⟩ := has_pass_of_exclusion exclude (castMatrix R) (castMatrix C) (selector R C)
    (fun i j => by change 0 ≤ (R i j : ℝ) ∧ (R i j : ℝ) ≤ 1; exact_mod_cast hR i j)
    (fun i j => by change 0 ≤ (C i j : ℝ) ∧ (C i j : ℝ) ≤ 1; exact_mod_cast hC i j)
    (lit a) v ha hv safe
  exact hfail t ht hp

/-- Both regrets of the actual rational output. Exclusion of physical
trajectories remains explicit until the analytic and cube proofs are joined. -/
theorem all_rational_of_exclusion (exclude : ExcludeRun)
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)] (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    Certified R C rationalTarget (paperOutput R C Clock.long rationalTarget) :=
  long_clock_if_excluded R C hR hC (oriented exclude R C hR hC)
    (oriented exclude (AlgorithmExit.swap C) (AlgorithmExit.swap R)
      (fun i j => hC j i) (fun i j => hR j i))

#print axioms all_rational_of_exclusion
end Feedback.AllGamesReduction

