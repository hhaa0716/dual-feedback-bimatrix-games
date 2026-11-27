import Feedback.EndpointEncoding

/-! Materialized rational payoff arrays and a shared dual normalization for
the sequential solver client. No choice of real representatives is used by
the data computations. -/
open scoped BigOperators
namespace Feedback.ExecutableQuery

def cache {α : Type*} {n : ℕ} (f : Fin n → α) : Fin n → α :=
  let rows := Vector.ofFn f
  fun i => rows[i.val]

@[simp] theorem cache_apply {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    cache f i = f i := by simp [cache]

variable {m n : ℕ}

/-- Compute the two vectors of base payoffs and the maximum column once;
materialize both endpoint blocks for the paired primal/dual LP call. -/
def raw [Nonempty (Fin n)] (p : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :
    Fin m ⊕ Fin m → Fin n → ℚ :=
  let base := cache (fun j => ∑ i, x i * R i j)
  let col := cache (fun j => ∑ i, x i * C i j)
  let top := Finset.univ.sup' Finset.univ_nonempty col
  let gap := cache (fun j => top-col j)
  let low := cache (fun i => cache (fun j => (1-p)*(R i j-base j)+p*gap j))
  let high := cache (fun i => cache (fun j => p*(R i j-base j)+(1-p)*gap j))
  fun i => Sum.elim low high i

theorem raw_eq [Nonempty (Fin n)] (p : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :
    raw p R C x = EndpointEncoding.rawMatrix p R C x := by
  funext i j
  cases i <;> simp [raw, EndpointEncoding.rawMatrix, EndpointEncoding.maxBaseQ,
    EndpointEncoding.baseQ, RationalStage.endpoint, cache_apply] <;> exact Or.inl rfl

def feedback (p : ℚ) (dual : Fin m ⊕ Fin m → ℚ) : Fin m → ℚ :=
  let denom := 1 - ∑ k, (p*dual (.inl k)+(1-p)*dual (.inr k))
  cache (fun i => ((1-p)*dual (.inl i)+p*dual (.inr i))/denom)

theorem feedback_eq {p : ℚ} {R : Fin m → Fin n → ℚ} {base gap : Fin n → ℚ}
    (z : RationalStage.Saddle (RationalStage.endpoint p R base gap)) :
    feedback p z.x = RationalStage.feedback z := by
  funext i
  exact cache_apply _ i

end Feedback.ExecutableQuery

