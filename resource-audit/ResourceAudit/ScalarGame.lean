import ResourceAudit.ScalarLPClient
import ResourceAudit.RationalGameResources

/-! The initialized finite algorithm driven solely by an exact scalar
oracle on finite binary strings. Computational fields use ordered rational
exits; correctness proofs of the oracle are erased. -/
namespace Feedback.ScalarGame
open ScalarLPClient OracleLift
variable {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
variable (lp : Oracle) (hlp : Exact lp)

def security : Solve (Fin m) (Fin n) :=
  fun M => ScalarLPClient.solve (Equiv.refl _) (Equiv.refl _) M lp hlp

def endpoint : Solve (Fin m ⊕ Fin m) (Fin n) :=
  fun M => ScalarLPClient.solve finSumFinEquiv.symm (Equiv.refl _) M lp hlp

def game (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :=
  RationalGameDriver.game R C (security lp hlp) (security lp hlp)
    (endpoint lp hlp) (endpoint lp hlp) c s

theorem security_eq : security (m:=m) (n:=n) lp hlp = ExactOracleReduction.security :=
  funext (fun M => ScalarLPClient.solve_eq _ _ M lp hlp)

theorem endpoint_eq : endpoint (m:=m) (n:=n) lp hlp = ExactOracleReduction.endpointOracle :=
  funext (fun M => ScalarLPClient.solve_eq _ _ M lp hlp)

theorem game_eq (R C : Mat (Fin m) (Fin n)) (c : Clock) (s : ℚ) :
    game lp hlp R C c s = RationalGameResources.exactGame R C c s := by
  simp only [game,security_eq,endpoint_eq,RationalGameResources.exactGame]

#print axioms game_eq
end Feedback.ScalarGame
