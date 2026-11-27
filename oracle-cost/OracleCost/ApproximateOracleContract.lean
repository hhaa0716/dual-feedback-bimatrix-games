import OracleCost.ApproximateEncodedCorrect
import OracleCost.ApproximateOraclePolynomial

/-! Output semantics and charged cost of the same integer execution. The
precision is fixed before the polynomial, and the polynomial is fixed
before the dimensions, length bound, and matrix. -/

namespace Feedback.ApproximateOracleContract
open Polynomial ApproximateEncodedOracle ApproximateCache
open scoped BigOperators

theorem fixed_precision (N : ℕ) (hN : 0 < N) :
    ∃ Q : ℕ[X], ∀ (L m n : ℕ) [NeZero m] [NeZero n], m ≤ L → n ≤ L →
      ∀ (A : Fin m → Fin n → ℚ) (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1),
      (∀ i j, |(A i j).num| ≤ (2 : ℤ)^L ∧ (A i j).den ≤ 2^L) →
      let result := solve A N
      let out := result.value
      Represents out (solveCached A N hN ha) ∧ result.ticks ≤ Q.eval L ∧
      (∀ i, (∑ j, A i j * rat (out.colNumerators[j], out.colDen)) ≤ rat out.upper) ∧
      (∀ j, rat out.lower ≤ ∑ i, rat (out.rowNumerators[i], out.rowDen) * A i j) ∧
      rat out.upper - rat out.lower ≤ 1/(N : ℚ) := by
  refine ⟨ApproximateOraclePolynomial.witness X (6*N) (6*N), ?_⟩
  intro L m n _ _ hm hn A ha hw
  dsimp only
  have h := solve_correct A N hN ha
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [ApproximateOraclePolynomial.witness_eval, eval_X]
    exact solve_ticks A N L L (6*N) ha hw (6*N).lt_two_pow_self.le hm hn
  · intro i
    simp only [h.col, h.upper]
    exact (solveCached A N hN ha).primal i
  · intro j
    simp only [h.row, h.lower]
    exact (solveCached A N hN ha).dual j
  · rw [h.upper, h.lower]
    exact (solveCached A N hN ha).gap

#print axioms fixed_precision
end Feedback.ApproximateOracleContract
