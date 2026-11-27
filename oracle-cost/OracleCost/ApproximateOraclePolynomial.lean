import OracleCost.ApproximateEncodedCost
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A genuine univariate natural-coefficient polynomial evaluating to the
whole charged oracle budget. Both the dimension and the coefficient width
can themselves be polynomials of an underlying encoding length. -/

noncomputable section
open Polynomial
namespace Feedback.ApproximateOraclePolynomial

open ApproximateEncodedOracle ApproximateRoundMeter

/-- Lift the four phases of the charge calculation to positive polynomial
arithmetic. Its arguments are the dimension bound, coefficient width, bit
bound for the resolution and the resolution itself. -/
def formula {R : Type*} [Semiring R] (L d k K : R) : R :=
  let U := L*K^2
  let B := (L+1)+(U+1)+(K+1)+((L+1)+(U+1)+(K+1)+1)*(U+1)
  let W := L+1+B+d*(L+1)
  let kernel := 3*(L+2*k+6)^2 + 4*L*L*(d+k+3)^2 +
    U*((2*L*L+8*L+5*L+3)*(3*B+6)^2)
  let dot := L*(5*L*(W+2)^2)
  let select := 3*L*(2*W+2)^2
  let scale := (W+B+U+2)^2
  kernel + ((dot+dot+(B+U+2)^2)+select+select+scale+scale)

theorem formula_nat (L d k K : ℕ) :
    formula L d k K = oraclePolynomial L d k K := rfl

theorem eval_formula (size width bit resolution : ℕ[X]) (L : ℕ) :
    (formula size width bit resolution).eval L =
      oraclePolynomial (size.eval L) (width.eval L) (bit.eval L) (resolution.eval L) := by
  rw [← formula_nat]
  simp [formula]

/-- The precision parameters are fixed. The polynomial input specifies
the coefficient bit-width allowed at each original input length. -/
def witness (P : ℕ[X]) (k K : ℕ) : ℕ[X] := formula X P (C k) (C K)

theorem witness_eval (P : ℕ[X]) (k K L : ℕ) :
    (witness P k K).eval L = oraclePolynomial L (P.eval L) k K := by
  simpa only [witness, eval_X, eval_C] using eval_formula X P (C k) (C K) L

theorem exists_witness (P : ℕ[X]) (k K : ℕ) :
    ∃ Q : ℕ[X], ∀ L, Q.eval L = oraclePolynomial L (P.eval L) k K :=
  ⟨witness P k K, witness_eval P k K⟩

private theorem cache_mono {L M K J U V : ℕ} (hL : L ≤ M) (hK : K ≤ J) (hU : U ≤ V) :
    polyWidth L L U K ≤ polyWidth M M V J := by
  unfold polyWidth
  gcongr

private theorem core_mono {L M K J : ℕ} (hL : L ≤ M) (hK : K ≤ J) :
    corePolynomial L K ≤ corePolynomial M J := by
  have hU : L*K^2 ≤ M*J^2 := by gcongr
  have hB := cache_mono hL hK hU
  dsimp only [corePolynomial]
  gcongr

private theorem kernel_mono {L M d e k t K J : ℕ}
    (hL : L ≤ M) (hd : d ≤ e) (hk : k ≤ t) (hK : K ≤ J) :
    ApproximateOracleKernel.budget L d k K ≤ ApproximateOracleKernel.budget M e t J := by
  have hc := core_mono hL hK
  unfold ApproximateOracleKernel.budget
  gcongr

private theorem tail_mono {L M d e B C U V : ℕ}
    (hL : L ≤ M) (hd : d ≤ e) (hB : B ≤ C) (hU : U ≤ V) :
    tailBudget L d B U ≤ tailBudget M e C V := by
  have hw : EncodedReadout.width L d B ≤ EncodedReadout.width M e C := by
    unfold EncodedReadout.width
    gcongr
  dsimp only [tailBudget]
  gcongr

theorem oracle_mono {L M d e k t K J : ℕ}
    (hL : L ≤ M) (hd : d ≤ e) (hk : k ≤ t) (hK : K ≤ J) :
    oraclePolynomial L d k K ≤ oraclePolynomial M e t J := by
  have hU : L*K^2 ≤ M*J^2 := by gcongr
  exact Nat.add_le_add (kernel_mono hL hd hk hK)
    (tail_mono hL hd (cache_mono hL hK hU) hU)

/-- Substitute distinct polynomial bounds for all four integer parameters. -/
theorem oracle_le_formula (S P J H : ℕ[X]) (x L d k K : ℕ)
    (hL : L ≤ S.eval x) (hd : d ≤ P.eval x) (hk : k ≤ J.eval x) (hK : K ≤ H.eval x) :
    oraclePolynomial L d k K ≤ (formula S P J H).eval x := by
  rw [eval_formula]
  exact oracle_mono hL hd hk hK

theorem oracle_le_witness (P : ℕ[X]) (k K L d : ℕ) (hd : d ≤ P.eval L) :
    oraclePolynomial L d k K ≤ (witness P k K).eval L := by
  rw [witness_eval]
  exact oracle_mono le_rfl hd le_rfl le_rfl

/-- The value of the displayed polynomial bounds the charges actually incurred
by the solver on any matrix whose dimensions and coefficient width fit. -/
theorem solve_ticks_le_witness {m n : ℕ} [NeZero m] [NeZero n]
    (A : Fin m → Fin n → ℚ) (N L d k : ℕ) (P : ℕ[X])
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1)
    (hd : ∀ i j, |(A i j).num| ≤ (2:ℤ)^d ∧ (A i j).den ≤ 2^d)
    (hk : 6*N ≤ 2^k) (hm : m ≤ L) (hn : n ≤ L) (hw : d ≤ P.eval L) :
    (solve A N).ticks ≤ (witness P k (6*N)).eval L :=
  (solve_ticks A N L d k ha hd hk hm hn).trans (oracle_le_witness P k (6*N) L d hw)

#print axioms exists_witness
#print axioms solve_ticks_le_witness

end Feedback.ApproximateOraclePolynomial
