import ResourceAudit.ScalarGame

/-! A single execution returns its paired and scalar counts together with the
profile. Both initialization results are shared by branching, orientation and
the chosen anchor. In each orientation the number of scalar minima per endpoint
query is constant, so one multiplication charges that actual paired transcript. -/
namespace Feedback.ScalarCallAccount
open RationalOracleLoop ScalarLPClient AlgorithmExit OracleLift

/-- Number of coordinates minimized by the scalar client in this matrix shape. -/
abbrev charge (m n : ℕ) := QueryEncodingLength.dim m n

theorem recover_charge {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {m n : ℕ} (rOrd : Fin m ≃ ι) (cOrd : Fin n ≃ κ) (M : ι → κ → ℚ) (lp : Oracle) :
    (ScalarTranscript.recover (query rOrd cOrd M lp) (charge m n) le_rfl).1 = charge m n :=
  ScalarTranscript.recover_calls _ _ _

variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (lp : Oracle) (hlp : Exact lp)
variable (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ)

/-- Paired calls, scalar calls and the final optional profile, in one execution. -/
def measure : ℕ × ℕ × Option (Profile m n) :=
  let row := ScalarGame.security lp hlp R
  let col := ScalarGame.security lp hlp (swap C)
  let init := charge m n + charge n m
  if row.v ≤ s ∧ col.v ≤ s then (2, init, some (col.y, row.y))
  else if col.v ≤ row.v then
    let result := run R C (ScalarGame.endpoint lp hlp) c s row.x
    (2 + result.1, init + result.1 * charge (m+m) n, result.2)
  else
    let result := run (swap C) (swap R) (ScalarGame.endpoint lp hlp) c s col.x
    (2 + result.1, init + result.1 * charge (n+n) m, result.2.map Prod.swap)

theorem paired_output_eq :
    ((measure lp hlp R C c s).1, (measure lp hlp R C c s).2.2) = ScalarGame.game lp hlp R C c s := by
  simp only [measure, ScalarGame.game, RationalGameDriver.game]
  split_ifs <;> rfl

theorem scalar_eq :
    (measure lp hlp R C c s).2.1 = RationalGameResources.scalarCalls R C c s := by
  simp only [measure, RationalGameResources.scalarCalls, RationalGameResources.exactGame,
    RationalGameDriver.game, ScalarGame.security_eq, ScalarGame.endpoint_eq]
  split_ifs <;> simp_all [charge, QueryEncodingLength.dim, Nat.add_assoc] <;> ring

theorem call_bounds :
    (measure lp hlp R C c s).1 ≤ 2+2*c.T ∧
    (measure lp hlp R C c s).2.1 ≤ 2*(m+n+1)+2*c.T*(2*(m+n)+1) := by
  have he := congrArg Prod.fst ((paired_output_eq lp hlp R C c s).trans (ScalarGame.game_eq lp hlp R C c s))
  exact ⟨he ▸ (RationalGameResources.call_bounds R C c s).1,
    (scalar_eq lp hlp R C c s) ▸ (RationalGameResources.call_bounds R C c s).2⟩

#print axioms recover_charge
#print axioms paired_output_eq
#print axioms scalar_eq
#print axioms call_bounds

end Feedback.ScalarCallAccount

