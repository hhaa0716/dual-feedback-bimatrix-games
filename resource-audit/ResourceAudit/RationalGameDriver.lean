import ResourceAudit.RationalOracleLoop

/-! Computable security initialization and orientation selection for the full
rational oracle client. This wrapper charges the two security programs and
transposes the result back after running on a higher column-security anchor. -/
namespace Feedback.RationalGameDriver
open RationalOracleLoop

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (R C : Fin m → Fin n → ℚ)
    (securityR : OracleLift.Solve (Fin m) (Fin n)) (securityC : OracleLift.Solve (Fin n) (Fin m))
    (rowEndpoint : Query m n) (colEndpoint : Query n m)

def game (c : Clock) (s : ℚ) : ℕ × Option (Profile m n) :=
  let row := securityR R
  let col := securityC (AlgorithmExit.swap C)
  if row.v ≤ s ∧ col.v ≤ s then (2,some (col.y,row.y))
  else if col.v ≤ row.v then
    let result := run R C rowEndpoint c s row.x
    (2+result.1,result.2)
  else
    let result := run (AlgorithmExit.swap C) (AlgorithmExit.swap R) colEndpoint c s col.x
    (2+result.1,result.2.map Prod.swap)

theorem game_calls (c : Clock) (s : ℚ) :
    (game R C securityR securityC rowEndpoint colEndpoint c s).1 ≤ 2+2*c.T := by
  dsimp only [game]
  split
  · omega
  · split
    · exact Nat.add_le_add_left (run_calls R C rowEndpoint c s _) 2
    · exact Nat.add_le_add_left (run_calls (AlgorithmExit.swap C) (AlgorithmExit.swap R)
        colEndpoint c s _) 2

#print axioms game_calls
end Feedback.RationalGameDriver

