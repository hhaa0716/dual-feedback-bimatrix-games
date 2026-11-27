import HostCost.HostFilterExecution
import HostCost.HostRoundPolynomial

/-! The complete filter, including its clock and initial bank, has a
polynomial charge as a function of the explicit encoding length. -/
noncomputable section
namespace Feedback.HostRoundPolynomial
open Polynomial HostPhysicalRound HostFilterExecution HostEndpointCost

def setupPolynomial (c : Clock) : ℕ[X] :=
  (C c.K+5)*(C (HostClockTable.fixedBits c)+2)^2+
    (C (HostClockTable.fixedBits c)+X+2)^2+X*(X+2)

def filterBudget (c : Clock) : ℕ[X] :=
  setupPolynomial c + 1 + C c.T*(driverBudget c+1)

def outputWidthPoly (c : Clock) : ℕ[X] := 5*rowPoly (2*X) (driverWidthPoly c)

theorem setup_bound (c : Clock) {m J : ℕ} (hm : m ≤ J) :
    setup c m J ≤ (setupPolynomial c).eval J := by
  simp [setupPolynomial,setup]
  gcongr

theorem eval_outputWidth (c : Clock) (J : ℕ) :
    (outputWidthPoly c).eval J = 5*rowWidth (2*J) (driverWidth c J) := by
  simp [outputWidthPoly,eval_row,eval_driverWidth]

theorem filter_resources {m n : ℕ} [NeZero m] [NeZero n] (c : Clock)
    (R C : Fin m → Fin n → ℤ) (H : ℤ) (anchor : Strategy m) (J : ℕ)
    (hm : m ≤ J) (hn : n ≤ J) (hA : StrategyOK (driverWidth c J) anchor)
    (hH : 0 < H) (bH : H ≤ (2:ℤ)^(driverWidth c J))
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ H) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ H) :
    let b := run c R C H anchor
    (∀ p, b.result = some p → HostOutput.Between p ((outputWidthPoly c).eval J)) ∧
      b.visits ≤ c.T ∧ b.ticks ≤ (filterBudget c).eval J := by
  obtain ⟨hk,hd,_,_⟩ := driver_width_caps c hm hn
  obtain ⟨out,vis,ticks⟩ := resources c R C H anchor (2*J) (driverWidth c J) J
    (by omega) (by omega) (hm.trans Nat.lt_two_pow_self.le) hk hd hA hH bH hR hC
  have hs := setup_bound c hm
  have hr := driver_round c hm hn
  rw [eval_outputWidth]
  refine ⟨out,vis,ticks.trans ?_⟩
  simp only [filterBudget,eval_add,eval_C,eval_mul,eval_one]
  gcongr

end Feedback.HostRoundPolynomial
