import ResourceAudit.RationalGameDriver
import ResourceAudit.RationalOracleRunSound

/-! Any two exact security LP returns and any two exact oriented endpoint
oracles can be used. The sole remaining termination hypotheses below are
the two high-anchor passing statements at the chosen clock and accuracy. -/
noncomputable section
namespace Feedback.RationalGameCorrect
open RationalOracleLoop RationalOracleSound RationalOracleTrajectory
open RationalStage RationalGateOutput AlgorithmExit

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℚ)
    (securityR : OracleLift.Solve (Fin m) (Fin n)) (securityC : OracleLift.Solve (Fin n) (Fin m))
    (rowEndpoint : Query m n) (colEndpoint : Query n m)

private theorem from_real {s : ℚ} {xy : Profile m n}
    (he : eqm (s:ℝ) (castMatrix R) (castMatrix C) (lit xy.1) (lit xy.2)) : Good R C s xy :=
  ⟨(eqm_cast_iff s R C _ _).mp he, ((eqm_iff_regrets _ _ _ _).mp he).2.2⟩

/-- Soundness even for a clock on which termination has not been shown. -/
theorem game_sound (c : Clock) (s : ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1/5) {xy : Profile m n}
    (ho : (RationalGameDriver.game R C securityR securityC rowEndpoint colEndpoint c s).2 = some xy) :
    Good R C s xy := by
  let r := securityR R
  let v := securityC (swap C)
  change (if r.v ≤ s ∧ v.v ≤ s then (2, some (v.y,r.y)) else if v.v ≤ r.v then
    (2+(run R C rowEndpoint c s r.x).1, (run R C rowEndpoint c s r.x).2) else
    (2+(run (swap C) (swap R) colEndpoint c s v.x).1,
      (run (swap C) (swap R) colEndpoint c s v.x).2.map Prod.swap) : ℕ × Option (Profile m n)).2 =
      some xy at ho
  by_cases low : r.v ≤ s ∧ v.v ≤ s
  · simp only [if_pos low,Option.some.injEq] at ho
    subst xy
    apply from_real
    apply init_low_sound r.toSecurity v.toSecurity
    · intro i j
      change 0 ≤ (R i j : ℝ)
      exact_mod_cast (hR i j).1
    · intro i j
      change 0 ≤ (C i j : ℝ)
      exact_mod_cast (hC i j).1
    · change (r.v : ℝ) ≤ s
      exact_mod_cast low.1
    · change (v.v : ℝ) ≤ s
      exact_mod_cast low.2
  · rw [if_neg low] at ho
    by_cases dir : v.v ≤ r.v
    · rw [if_pos dir] at ho
      exact RationalOracleRunSound.run_sound R C rowEndpoint c s r.x hR hC r.simplex_x hs hs' ho
    · rw [if_neg dir] at ho
      cases ho' : (run (swap C) (swap R) colEndpoint c s v.x).2 with
      | none => simp [ho'] at ho
      | some pair =>
        have hp : pair.swap = xy := by simpa [ho'] using ho
        subst xy
        have good := RationalOracleRunSound.run_sound (swap C) (swap R) colEndpoint c s v.x
          (fun i j => hC j i) (fun i j => hR j i) v.simplex_x hs hs' ho'
        apply from_real
        exact swap_output ((eqm_cast_iff s (swap C) (swap R) _ _).mpr good.1)

/-- The two high-security branches are distinct and use the same actual
oracles as the rational client. A passing paper round suffices for the
first repaired answer to exist in the executed trace. -/
theorem game_returns (c : Clock) (s : ℚ) (hs : 0 < s) (hs' : s ≤ 1/2)
    (rowHit : (securityC (swap C)).v ≤ (securityR R).v → s < (securityR R).v →
      ∃ t < c.T, Passing R C rowEndpoint c s (securityR R).x t)
    (colHit : (securityR R).v < (securityC (swap C)).v → s < (securityC (swap C)).v →
      ∃ t < c.T, Passing (swap C) (swap R) colEndpoint c s (securityC (swap C)).x t) :
    ∃ xy, (RationalGameDriver.game R C securityR securityC rowEndpoint colEndpoint c s).2 = some xy := by
  let r := securityR R
  let v := securityC (swap C)
  dsimp only [RationalGameDriver.game]
  by_cases low : r.v ≤ s ∧ v.v ≤ s
  · rw [if_pos low]
    exact ⟨_,rfl⟩
  · rw [if_neg low]
    by_cases dir : v.v ≤ r.v
    · rw [if_pos dir]
      obtain ⟨j,hj,hp⟩ := rowHit dir (lt_of_not_ge (fun hr => low ⟨hr,dir.trans hr⟩))
      cases ho : (run R C rowEndpoint c s r.x).2 with
      | none => exact False.elim (((run_none_iff R C rowEndpoint c s r.x hs hs').mp ho) j hj hp)
      | some xy => exact ⟨xy,rfl⟩
    · rw [if_neg dir]
      have hd := lt_of_not_ge dir
      obtain ⟨j,hj,hp⟩ := colHit hd (lt_of_not_ge (fun hv => low ⟨hd.le.trans hv,hv⟩))
      cases ho : (run (swap C) (swap R) colEndpoint c s v.x).2 with
      | none => exact False.elim (((run_none_iff (swap C) (swap R) colEndpoint c s v.x hs hs').mp ho) j hj hp)
      | some xy => exact ⟨xy.swap,rfl⟩

#print axioms game_sound
#print axioms game_returns
end Feedback.RationalGameCorrect


