import ResourceAudit.PolytopeEncoding

/-! Reindex the extreme-point encoding by arbitrary finite variable and
constraint types. In particular, structured saddle constraints need not
implement a second indexing convention. -/

noncomputable section
open scoped BigOperators

namespace Feedback.PolytopeEncoding

/-- The encoding is for the given extreme point of the specified rational
system, with one denominator for all its coordinates. -/
theorem bounded_typed_extreme_point {ρ δ : Type*} [Fintype ρ] [Fintype δ]
    (A : ρ → δ → ℚ) (r : ρ → ℚ) {b : ℕ}
    (hA : ∀ i j, |(A i j).num| ≤ (2 : ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hr : ∀ i, |(r i).num| ≤ (2 : ℤ)^b ∧ (r i).den ≤ 2^b)
    (P : Set (δ → ℝ))
    (hP : ∀ y, y ∈ P ↔ ∀ i, (∑ j, (A i j : ℝ) * y j) ≤ (r i : ℝ))
    {x : δ → ℝ} (hx : x ∈ P.extremePoints ℝ) :
    let d := Fintype.card δ
    let m := Fintype.card ρ
    let e := b+b*(d+1)
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2 : ℤ)^((d+(m+(e+e)))*d) ∧ ∃ N : δ → ℤ,
      (∀ j, |N j| ≤ (2 : ℤ)^((d+(m+(e+e)))*d)) ∧ (fun j => (N j : ℝ)/D) = x := by
  classical
  let er := Fintype.equivFin ρ
  let ec := Fintype.equivFin δ
  let T := LinearEquiv.funCongrLeft ℝ ℝ ec.symm
  let A' : Matrix (Fin (Fintype.card ρ)) (Fin (Fintype.card δ)) ℚ :=
    fun i j => A (er.symm i) (ec.symm j)
  let r' := fun i => r (er.symm i)
  let Q := T '' P
  have hQ (y) : y ∈ Q ↔ ∀ i, (∑ j, (A' i j : ℝ) * y j) ≤ (r' i : ℝ) := by
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      change (∑ j, (A (er.symm i) (ec.symm j) : ℝ)*z (ec.symm j)) ≤ (r (er.symm i) : ℝ)
      rw [ec.symm.sum_comp (fun j => (A (er.symm i) j : ℝ)*z j)]
      exact (hP z).1 hz _
    · intro hy
      refine ⟨fun j => y (ec j), (hP _).2 ?_, ?_⟩
      · intro i
        calc
          _ = ∑ j, (A i (ec.symm j) : ℝ)*y j := by
            simpa only [Equiv.symm_apply_apply] using
              ec.sum_comp (fun j => (A i (ec.symm j) : ℝ)*y j)
          _ ≤ (r i : ℝ) := by simpa only [A', r', Equiv.symm_apply_apply] using hy (er i)
      · funext j
        change y (ec (ec.symm j)) = y j
        rw [ec.apply_symm_apply]
  have hT : T x ∈ Q.extremePoints ℝ := by
    change T x ∈ (T '' P).extremePoints ℝ
    rw [← image_extremePoints (𝕜 := ℝ) T P]
    exact Set.mem_image_of_mem _ hx
  obtain ⟨D, hd, hb, N, hN, hEq⟩ := bounded_at_rational_extreme A' r'
    (fun i j => hA (er.symm i) (ec.symm j)) (fun i => hr (er.symm i)) Q hQ hT
  refine ⟨D, hd, hb, fun j => N (ec j), fun j => hN (ec j), ?_⟩
  funext j
  have he := congrFun hEq (ec j)
  change (N (ec j) : ℝ)/D = x (ec.symm (ec j)) at he
  simpa only [Equiv.symm_apply_apply] using he

/-- Existence follows by taking an extreme point of a nonempty compact
polytope and applying the same fixed-point bound. -/
theorem exists_bounded_typed_point {ρ δ : Type*} [Fintype ρ] [Fintype δ]
    (A : ρ → δ → ℚ) (r : ρ → ℚ) {b : ℕ}
    (hA : ∀ i j, |(A i j).num| ≤ (2 : ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hr : ∀ i, |(r i).num| ≤ (2 : ℤ)^b ∧ (r i).den ≤ 2^b)
    (P : Set (δ → ℝ))
    (hP : ∀ x, x ∈ P ↔ ∀ i, (∑ j, (A i j : ℝ) * x j) ≤ (r i : ℝ))
    (hc : IsCompact P) (hn : P.Nonempty) :
    let d := Fintype.card δ
    let m := Fintype.card ρ
    let e := b+b*(d+1)
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ (2 : ℤ)^((d+(m+(e+e)))*d) ∧ ∃ N : δ → ℤ,
      (∀ j, |N j| ≤ (2 : ℤ)^((d+(m+(e+e)))*d)) ∧ (fun j => (N j : ℝ)/D) ∈ P := by
  obtain ⟨x, hx⟩ := hc.extremePoints_nonempty hn
  obtain ⟨D, hd, hb, N, hN, he⟩ := bounded_typed_extreme_point A r hA hr P hP hx
  exact ⟨D, hd, hb, N, hN, he.symm ▸ hx.1⟩

#print axioms bounded_typed_extreme_point
#print axioms exists_bounded_typed_point

end Feedback.PolytopeEncoding
