import ResourceAudit.RationalGameCorrect
import Feedback.PhysicalConclusion

/-! The quantified cube inequality forces the executable rational LP client
to return a profile on every game, for every pair of security oracles and
every pair of oriented endpoint oracles. -/
noncomputable section
namespace Feedback.RationalGameCube
open AlgorithmExit AllGamesReduction RationalStage RationalGateOutput RationalOracleLoop

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℚ)
    (securityR : OracleLift.Solve (Fin m) (Fin n)) (securityC : OracleLift.Solve (Fin n) (Fin m))
    (rowEndpoint : Query m n) (colEndpoint : Query n m)

private theorem oriented (exclude : ExcludeRun)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (row : Saddle R) (hv : rationalTarget < row.v) :
    ∃ t < Clock.long.T, RationalOracleTrajectory.Passing R C rowEndpoint .long rationalTarget row.x t := by
  have castTarget : (rationalTarget : ℝ) = target := by norm_num [rationalTarget,target]
  have hvalue : target < (row.v : ℝ) := by
    rw [←castTarget]
    exact_mod_cast hv
  obtain ⟨t,ht,hp⟩ := has_pass_of_exclusion exclude (castMatrix R) (castMatrix C)
    (OracleLift.selector R C rowEndpoint)
    (fun i j => by change 0 ≤ (R i j : ℝ) ∧ (R i j : ℝ) ≤ 1; exact_mod_cast hR i j)
    (fun i j => by change 0 ≤ (C i j : ℝ) ∧ (C i j : ℝ) ≤ 1; exact_mod_cast hC i j)
    (lit row.x) (row.v:ℝ) row.toSecurity.maxMix hvalue row.toSecurity.maxBound
  exact ⟨t,ht,by simpa only [RationalOracleTrajectory.Passing,castTarget] using hp⟩

/-- The actual counted output, rational equilibrium, two real regrets and
total paired-LP call bound on an arbitrary rectangular rational game. -/
theorem game_of_cube (cube : PhysicalConclusion.UniversalBound)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) :
    let result := RationalGameDriver.game R C securityR securityC rowEndpoint colEndpoint .long rationalTarget
    ∃ xy, result.2 = some xy ∧ RationalOracleSound.Good R C rationalTarget xy ∧
      result.1 ≤ 2 + 2*Clock.long.T := by
  have exc := PhysicalConclusion.exclude_of_cube cube
  obtain ⟨xy,ho⟩ := RationalGameCorrect.game_returns R C securityR securityC rowEndpoint colEndpoint
    .long rationalTarget (by norm_num [rationalTarget]) (by norm_num [rationalTarget])
    (fun _ hv => oriented R C rowEndpoint exc hR hC _ hv)
    (fun _ hv => oriented (swap C) (swap R) colEndpoint exc (fun i j => hC j i)
      (fun i j => hR j i) _ hv)
  exact ⟨xy,ho,
    RationalGameCorrect.game_sound R C securityR securityC rowEndpoint colEndpoint .long rationalTarget
      hR hC (by norm_num [rationalTarget]) (by norm_num [rationalTarget]) ho,
    RationalGameDriver.game_calls R C securityR securityC rowEndpoint colEndpoint .long rationalTarget⟩

#print axioms game_of_cube
end Feedback.RationalGameCube
