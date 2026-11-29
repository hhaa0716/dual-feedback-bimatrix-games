import Feedback.AlgorithmExit

/-! # Rational repair of a candidate that passes an actual real-valued gate

For rational payoff tables and a rational candidate, the best-response
comparisons, both regret tests and the repair weights commute with the
embedding into the reals. Hence using the rational formula returns a
rational pair which satisfies the two real regret bounds.
-/
noncomputable section
open scoped BigOperators
open Feedback.AlgorithmExit Feedback.WeightedTest

namespace Feedback.RationalGateOutput

variable {m n : ℕ}

def lit (x : Fin m → ℚ) : Fin m → ℝ := fun i => (x i : ℝ)

def table (R : Fin m → Fin n → ℚ) : Fin m → Fin n → ℝ := fun i j => (R i j : ℝ)

theorem cast_pay (x a : Fin m → ℚ) : pay (lit x) (lit a) = ((pay x a : ℚ) : ℝ) := by
  simp [pay, lit]

theorem cast_dev (M : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) (i : Fin m) :
    dev (table M) (lit x) (lit y) i = ((dev M x y i : ℚ) : ℝ) := by
  simp [dev, pay, table, lit]

theorem cast_toward (w : ℚ) (x : Fin m → ℚ) (i : Fin m) :
    toward (w : ℝ) (lit x) i = lit (toward w x i) := by
  ext k
  by_cases h : k = i <;> simp [toward, pureAt, lit, h]

theorem cast_corrected (s : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ)
    (y : Fin n → ℚ) (i : Fin m) (j : Fin n) :
    corrected (s : ℝ) (table R) (table C) (lit x) (lit y) i j =
    (lit (corrected s R C x y i j).1, lit (corrected s R C x y i j).2) := by
  have hswap : swap (table C) = table (swap C) := rfl
  simp only [corrected, hswap, cast_dev, Rat.cast_lt, ← Rat.cast_div, cast_toward]
  split <;> simp_all
  split <;> simp_all

theorem mixed_cast_iff (x : Fin m → ℚ) : mixed (lit x) ↔ mixed x := by
  simp only [mixed, lit, Rat.cast_nonneg, ← Rat.cast_sum]
  norm_cast

theorem best_cast_iff (M : Fin m → Fin n → ℚ) (y : Fin n → ℚ) (i : Fin m) :
    best (table M) (lit y) i ↔ best M y i := by
  change (∀ k, pay (lit y) (lit (M k)) ≤ pay (lit y) (lit (M i))) ↔ _
  simp [cast_pay, best]

theorem eqm_cast_iff (s : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) :
    eqm (s : ℝ) (table R) (table C) (lit x) (lit y) ↔ eqm s R C x y := by
  simp only [eqm, mixed_cast_iff, show swap (table C) = table (swap C) from rfl,
    cast_dev, Rat.cast_le]

variable [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- A candidate may have passed the target test or the reference test.
Both best responses can be selected by exact rational comparisons. -/
theorem weighted_candidate_output (s : ℚ) (r : ℝ) (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℚ) (y : Fin n → ℚ) (hx : mixed x) (hy : mixed y)
    (i : Fin m) (j : Fin n) (hi : best R y i) (hj : best (swap C) x j)
    (hs : 0 < s) (hsr : (s : ℝ) ≤ r) (hr : r ≤ 1/2)
    (gate : psi r (rowRegret (table R) (lit x) (lit y)) (colRegret (table C) (lit x) (lit y)) ≤
      (s : ℝ)*(1-r)/(1-s)) :
    let z := corrected s R C x y i j
    eqm s R C z.1 z.2 ∧
    rowRegret (table R) (lit z.1) (lit z.2) ≤ (s : ℝ) ∧
      colRegret (table C) (lit z.1) (lit z.2) ≤ (s : ℝ) := by
  have hi' := (best_cast_iff R y i).mpr hi
  have hj' : best (swap (table C)) (lit x) j := (best_cast_iff (swap C) x j).mpr hj
  have hx' := (mixed_cast_iff x).mpr hx
  have hy' := (mixed_cast_iff y).mpr hy
  obtain ⟨hrow,hcol⟩ := regrets_at_best (table R) (table C) (lit x) (lit y) hi' hj'
  rw [hrow, hcol, psi_eq_max_endpoints hr, max_le_iff] at gate
  have hw := ExitLP.transfer_endpoints hsr hr (best_dev_nonneg hx' hi')
    (best_dev_nonneg hy' hj') gate
  have hunit (M : Fin m → Fin n → ℚ) (hM : ∀ k l, 0 ≤ M k l ∧ M k l ≤ 1) :
      ∀ k l, 0 ≤ table M k l ∧ table M k l ≤ 1 := by
    intro k l
    change 0 ≤ (M k l : ℝ) ∧ (M k l : ℝ) ≤ 1
    exact ⟨by exact_mod_cast (hM k l).1, by exact_mod_cast (hM k l).2⟩
  have hz := corrected_sound (table R) (table C) (hunit R hR) (hunit C hC)
    (lit x) (lit y) hx' hy' i j hi' hj' (by exact_mod_cast hs) hw.1 hw.2
  rw [cast_corrected] at hz
  exact ⟨(eqm_cast_iff s R C _ _).mp hz,
    ((eqm_iff_regrets (table R) (table C) _ _).mp hz).2.2⟩

/-- With a rational passing candidate, a rational pair satisfies the real
two-regret definition even before fixing a tie-breaking rule. -/
theorem exists_rational_output (s : ℚ) (r : ℝ) (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℚ) (y : Fin n → ℚ) (hx : mixed x) (hy : mixed y)
    (hs : 0 < s) (hsr : (s : ℝ) ≤ r) (hr : r ≤ 1/2)
    (gate : psi r (rowRegret (table R) (lit x) (lit y)) (colRegret (table C) (lit x) (lit y)) ≤
      (s : ℝ)*(1-r)/(1-s)) :
    ∃ (a : Fin m → ℚ) (b : Fin n → ℚ), eqm s R C a b ∧
      rowRegret (table R) (lit a) (lit b) ≤ (s : ℝ) ∧
      colRegret (table C) (lit a) (lit b) ≤ (s : ℝ) := by
  obtain ⟨i, hi⟩ := exists_best R y
  obtain ⟨j, hj⟩ := exists_best (swap C) x
  exact ⟨_, _, weighted_candidate_output s r R C hR hC x y hx hy i j hi hj hs hsr hr gate⟩

#print axioms weighted_candidate_output
#print axioms exists_rational_output

theorem repaired_rational (s : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ)
    (y : Fin n → ℚ) : ∃ (a : Fin m → ℚ) (b : Fin n → ℚ),
    repairedPair s (table R) (table C) (lit x) (lit y) = (lit a, lit b) :=
  ⟨_, _, cast_corrected s R C x y _ _⟩

theorem roundOutput_rational_coordinates (s : ℚ) (r : ℝ) (R C : Fin m → Fin n → ℚ)
    (x : Fin m → ℚ)
    (first : EndpointSaddle (s : ℝ) (table R) (base (table R) (lit x)) (gap (table C) (lit x)))
    (second : EndpointSaddle r (table R) (base (table R) (feedbackRow s first.π))
      (gap (table C) (feedbackRow s first.π)))
    (q : Fin m → ℚ) (y₁ y₂ : Fin n → ℚ) (hq : feedbackRow s first.π = lit q)
    (hy₁ : first.y = lit y₁) (hy₂ : second.y = lit y₂) :
    ∃ (a : Fin m → ℚ) (b : Fin n → ℚ),
      roundOutput (table R) (table C) (lit x) first second = (lit a, lit b) := by
  classical
  unfold roundOutput
  split
  · rw [hy₁]
    exact repaired_rational s R C x y₁
  · dsimp only
    split
    · rename_i h
      let j : Fin n := Classical.choose h
      have hp : lit (pureAt (F := ℚ) j) = pureAt j := by
        ext k
        by_cases hk : k = j <;> simp [lit, pureAt, hk]
      change ∃ a b, repairedPair s (table R) (table C) (feedbackRow s first.π) (pureAt j) =
        (lit a, lit b)
      rw [hq, ← hp]
      exact repaired_rational s R C q (pureAt j)
    · rw [hy₂, hq]
      exact repaired_rational s R C q y₂

/-- Any of the three actual round tests returns a rational equilibrium
when this round's primal columns and first-dual feedback have rational
coordinates. The quantifiers refer to the same saddle outputs throughout. -/
theorem round_gates_rational (s : ℚ) (r : ℝ) (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℚ) (hx : mixed x) (hs : 0 < s) (hsr : (s : ℝ) ≤ r) (hr : r ≤ 1/2)
    (first : EndpointSaddle (s : ℝ) (table R) (base (table R) (lit x)) (gap (table C) (lit x)))
    (second : EndpointSaddle r (table R) (base (table R) (feedbackRow s first.π))
      (gap (table C) (feedbackRow s first.π)))
    (q : Fin m → ℚ) (y₁ y₂ : Fin n → ℚ) (hq : feedbackRow s first.π = lit q)
    (hy₁ : first.y = lit y₁) (hy₂ : second.y = lit y₂)
    (passed : first.value ≤ (s : ℝ) ∨ (∃ j : Fin n,
      psi s (rowRegret (table R) (feedbackRow s first.π) (pureAt j))
        (colRegret (table C) (feedbackRow s first.π) (pureAt j)) ≤ s) ∨
      second.value ≤ (s : ℝ)*(1-r)/(1-s)) :
    ∃ (a : Fin m → ℚ) (b : Fin n → ℚ),
      roundOutput (table R) (table C) (lit x) first second = (lit a, lit b) ∧ eqm s R C a b ∧
      rowRegret (table R) (lit a) (lit b) ≤ (s : ℝ) ∧
      colRegret (table C) (lit a) (lit b) ≤ (s : ℝ) := by
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs
  have hunit (M : Fin m → Fin n → ℚ) (hM : ∀ k l, 0 ≤ M k l ∧ M k l ≤ 1) :
      ∀ k l, 0 ≤ table M k l ∧ table M k l ≤ 1 := by
    intro k l
    change 0 ≤ (M k l : ℝ) ∧ (M k l : ℝ) ≤ 1
    exact ⟨by exact_mod_cast (hM k l).1, by exact_mod_cast (hM k l).2⟩
  obtain ⟨a,b,hab⟩ := roundOutput_rational_coordinates s r R C x first second q y₁ y₂ hq hy₁ hy₂
  have hout := roundOutput_sound (table R) (table C) (hunit R hR) (hunit C hC) (lit x)
    ((mixed_cast_iff x).mpr hx) hs0 hsr hr first second passed
  rw [hab] at hout
  exact ⟨a, b, hab, (eqm_cast_iff s R C a b).mp hout,
    ((eqm_iff_regrets (table R) (table C) _ _).mp hout).2.2⟩

#print axioms round_gates_rational

end Feedback.RationalGateOutput
