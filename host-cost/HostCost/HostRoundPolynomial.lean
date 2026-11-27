import HostCost.HostRoundWidthPolynomial
import HostCost.HostCandidatePolynomial
import OracleCost.ApproximateOraclePolynomial
import Feedback.ApproximateGrid

/-! A single natural-coefficient polynomial for the full charged round.
The common dimension, strategy width and grid dimension exponent may
themselves vary polynomially with the original encoding length. -/
noncomputable section
namespace Feedback.HostRoundPolynomial
open Polynomial HostPhysicalRound

def round_witness (c : Clock) (size bits dimBit : ℕ[X]) : ℕ[X] :=
  let U := rowPoly size bits
  let E := endpointPoly size bits
  let A := upperPoly size bits
  let S := strategyPoly size
  let center := (4+size*(C c.K+3))*(3*bits+4)^2
  let endpoint := (12*size*size+2*size+3)*(3*U+2)^2
  let oracle := (E+2)^2 + (size+size)*size*((8*E+13)*(E+2)^2)+
    ApproximateOraclePolynomial.formula size E (C 52) (C oracleRate)
  let feedback := (4*size+1)*(80+S+2)^2
  let gate := 3*(A+256+2)^2
  let scan := HostCandidatePolynomial.pureForm size size U+3*(3*U+80+2)^2
  let repair := HostCandidatePolynomial.repairForm size size U
  let update := C c.K*((6*size*size+13*size+1)*(2*C (HostClockTable.fixedBits c)+2*dimBit+U+2)^2)
  center+2*(endpoint+oracle+gate)+feedback+scan+repair+update+3

theorem round_eval (c : Clock) (size bits dimBit : ℕ[X]) (x : ℕ) :
    (round_witness c size bits dimBit).eval x =
      (limits c (size.eval x) (size.eval x) (size.eval x) (bits.eval x) (dimBit.eval x)).round := by
  simp [round_witness,HostControl.Limits.round,limits,eval_row,eval_strategy,eval_upper,
    eval_endpoint,ApproximateOraclePolynomial.eval_formula,HostCandidatePolynomial.eval_pureForm,
    HostCandidatePolynomial.eval_repairForm]

theorem round_mono (c : Clock) {m n L B d M N T W e : ℕ}
    (hm : m ≤ M) (hn : n ≤ N) (hL : L ≤ T) (hB : B ≤ W) (hd : d ≤ e) :
    (limits c m n L B d).round ≤ (limits c M N T W e).round := by
  have hr := row_mono hL hB
  have he := endpoint_mono hL hB
  have hu := upper_mono hL hB
  have hs := strategy_mono hL
  have ho := ApproximateOraclePolynomial.oracle_mono hL he (le_refl 52) (le_refl oracleRate)
  have hp := HostCandidatePolynomial.pure_mono hm hn hr
  have hrep := HostCandidatePolynomial.repair_mono hm hn hr
  dsimp only [HostControl.Limits.round,limits]
  gcongr

theorem round_le_witness (c : Clock) (size bits dimBit : ℕ[X]) (x m n L B d : ℕ)
    (hm : m ≤ size.eval x) (hn : n ≤ size.eval x) (hL : L ≤ size.eval x)
    (hB : B ≤ bits.eval x) (hd : d ≤ dimBit.eval x) :
    (limits c m n L B d).round ≤ (round_witness c size bits dimBit).eval x := by
  rw [round_eval]
  exact round_mono c hm hn hL hB hd

/-- A uniform input-dependent exponent covering an initial security strategy,
the positive input common denominator, the persistent grid and the clock. -/
def driverWidth (c : Clock) (J : ℕ) : ℕ :=
  c.K + HostClockTable.fixedBits c + J + strategyWidth (2*J) + J*(2*J*J+1)+8

def driverWidthPoly (c : Clock) : ℕ[X] :=
  C c.K + C (HostClockTable.fixedBits c) + X + strategyPoly (2*X) + X*(2*X*X+1)+8

theorem eval_driverWidth (c : Clock) (J : ℕ) :
    (driverWidthPoly c).eval J = driverWidth c J := by
  simp [driverWidthPoly,driverWidth,eval_strategy]

def driverBudget (c : Clock) : ℕ[X] := round_witness c (2*X) (driverWidthPoly c) X

theorem driver_round (c : Clock) {m n J : ℕ} (hm : m ≤ J) (hn : n ≤ J) :
    (limits c m n (2*J) (driverWidth c J) J).round ≤ (driverBudget c).eval J := by
  apply round_le_witness
  · simpa using (show m ≤ 2*J by omega)
  · simpa using (show n ≤ 2*J by omega)
  · simp
  · rw [eval_driverWidth]
  · simp

theorem driver_width_caps (c : Clock) {m n J : ℕ} (hm : m ≤ J) (hn : n ≤ J) :
    c.K ≤ 2^(driverWidth c J) ∧
    ApproximateGrid.qD c m ≤ 2^(driverWidth c J) ∧
    strategyWidth (2*J) ≤ driverWidth c J ∧ J*(m*n+m*n) ≤ driverWidth c J := by
  have hm' : m ≤ 2^J := hm.trans Nat.lt_two_pow_self.le
  have hg := HostClockTable.grid_bound c m J hm'
  rw [HostClockTable.grid_value] at hg
  have hs : m*n+m*n ≤ 2*J*J+1 := by
    have hmn := Nat.mul_le_mul hm hn
    nlinarith
  refine ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) ?_),
    hg.trans (Nat.pow_le_pow_right (by decide) ?_), ?_, (Nat.mul_le_mul_left J hs).trans ?_⟩
  all_goals unfold driverWidth; omega

end Feedback.HostRoundPolynomial
