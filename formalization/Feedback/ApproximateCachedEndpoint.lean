import Feedback.ApproximateEndpoint
import Feedback.ApproximateCachedSolve

/-! Materialized rational endpoint matrices. The finite-label conversion
and all regret entries are evaluated while building the two-dimensional
vector. The iterative solver and its final payoff evaluation both read
this table. Their complete returned certificate agrees with the original
oracle, including its two mixed strategies and both bounds. -/
namespace Feedback.ApproximateEndpoint

open ApproximateLP ApproximateCache RationalStage
variable {m n : ℕ}

def payoffTable (A : Fin m → Fin n → ℚ) : Fin m → Fin n → ℚ :=
  let entries := Vector.ofFn (fun i => Vector.ofFn (A i))
  fun i j => entries[i][j]

theorem payoffTable_eq (A : Fin m → Fin n → ℚ) : payoffTable A = A := by
  funext i j
  simp [payoffTable]

variable [NeZero m] [NeZero n]

private def onStoredTable (A B : Fin m → Fin n → ℚ) (h : B = A) (N : ℕ) (hN : 0 < N)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) : Certificate A (1/(N : ℚ)) :=
  let z := solveCached B N hN (h.symm ▸ ha)
  h ▸ z

private theorem onStoredTable_eq (A B : Fin m → Fin n → ℚ) (h : B = A)
    (N : ℕ) (hN : 0 < N) (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) :
    onStoredTable A B h N hN ha = solve A N hN ha := by
  subst B
  exact solveCached_eq_solve A N hN ha

/-- Cache both the flat rational payoff table and the iterative solve.
Restoring the sum-type labels only reindexes coordinates of its result. -/
def oracleCached (p : ℚ) (R : Fin m → Fin n → ℚ) (base gap : Fin n → ℚ)
    (N : ℕ) (hN : 0 < N) (hp : 0 ≤ p ∧ p ≤ 1)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hb : ∀ j, 0 ≤ base j ∧ base j ≤ 1)
    (hg : ∀ j, 0 ≤ gap j ∧ gap j ≤ 1) : Certificate (endpoint p R base gap) (1/(N : ℚ)) := by
  letI : NeZero (m+m) := ⟨by have := NeZero.pos m; omega⟩
  let e : (Fin m ⊕ Fin m) ≃ Fin (m+m) := finSumFinEquiv
  let A := fun k j => endpoint p R base gap (e.symm k) j
  exact restore (endpoint p R base gap) e (onStoredTable A (payoffTable A) (payoffTable_eq A)
    N hN (fun k j => endpoint_bounds _ _ _ _ hp hR hb hg (e.symm k) j))

theorem oracleCached_eq_oracle (p : ℚ) (R : Fin m → Fin n → ℚ) (base gap : Fin n → ℚ)
    (N : ℕ) (hN : 0 < N) (hp : 0 ≤ p ∧ p ≤ 1)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hb : ∀ j, 0 ≤ base j ∧ base j ≤ 1)
    (hg : ∀ j, 0 ≤ gap j ∧ gap j ≤ 1) :
    oracleCached p R base gap N hN hp hR hb hg = oracle p R base gap N hN hp hR hb hg := by
  simp only [oracleCached, onStoredTable_eq, oracle]

#print axioms oracleCached_eq_oracle

end Feedback.ApproximateEndpoint
