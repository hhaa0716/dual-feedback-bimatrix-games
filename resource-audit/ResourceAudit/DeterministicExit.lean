import ResourceAudit.ExitEncoding

/-! Deterministic rational gates and repairs. All computational definitions
in this file use finite sets, ordered indices and rational arithmetic. A
response tie or a passing-column tie is resolved by the smallest index. -/

namespace Feedback.DeterministicExit
open AlgorithmExit RationalGateOutput WeightedTest
open scoped BigOperators

variable {m n : ℕ}

private def maximizers (M : Fin m → Fin n → ℚ) (y : Fin n → ℚ) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∀ k, pay y (M k) ≤ pay y (M i)

private theorem maximizers_nonempty [Nonempty (Fin m)] (M : Fin m → Fin n → ℚ) (y : Fin n → ℚ) :
    (maximizers M y).Nonempty := by
  obtain ⟨i,hi⟩ := exists_best M y
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

/-- Compare the rational pure payoffs, then take the least maximizing index. -/
def bestMove [Nonempty (Fin m)] (M : Fin m → Fin n → ℚ) (y : Fin n → ℚ) : Fin m :=
  (maximizers M y).min' (maximizers_nonempty M y)

theorem bestMove_spec [Nonempty (Fin m)] (M : Fin m → Fin n → ℚ) (y : Fin n → ℚ) :
    best M y (bestMove M y) ∧ ∀ k, best M y k → bestMove M y ≤ k := by
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem (maximizers M y) (maximizers_nonempty M y))).2,
    fun k hk => ?_⟩
  have hm : k ∈ maximizers M y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  exact Finset.min'_le _ k hm

variable [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- The weighted score evaluated directly on the two rational regrets. -/
def score (p : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) : ℚ :=
  let a := dev R x y (bestMove R y)
  let b := dev (swap C) y x (bestMove (swap C) x)
  (1-p)*max a b + p*min a b

theorem score_cast (p : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) :
    (score p R C x y : ℝ) =
      psi (p:ℝ) (rowRegret (table R) (lit x) (lit y)) (colRegret (table C) (lit x) (lit y)) := by
  let i := bestMove R y
  let j := bestMove (swap C) x
  have hi := (best_cast_iff R y i).mpr (bestMove_spec R y).1
  have hj := (best_cast_iff (swap C) x j).mpr (bestMove_spec (swap C) x).1
  obtain ⟨ha,hb⟩ := regrets_at_best (table R) (table C) (lit x) (lit y) hi hj
  rw [ha,hb,show swap (table C) = table (swap C) from rfl,cast_dev,cast_dev]
  simp [score,psi,i,j,Rat.cast_max,Rat.cast_min]

def repair (s : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (y : Fin n → ℚ) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  corrected s R C x y (bestMove R y) (bestMove (swap C) x)

theorem repair_sound (s p : ℚ) (R C : Fin m → Fin n → ℚ)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (x : Fin m → ℚ) (y : Fin n → ℚ) (hx : mixed x) (hy : mixed y)
    (hs : 0 < s) (hsp : s ≤ p) (hp : p ≤ 1/2)
    (gate : score p R C x y ≤ s*(1-p)/(1-s)) :
    let a := repair s R C x y
    eqm s R C a.1 a.2 ∧
      rowRegret (table R) (lit a.1) (lit a.2) ≤ (s:ℝ) ∧
      colRegret (table C) (lit a.1) (lit a.2) ≤ (s:ℝ) := by
  apply weighted_candidate_output s (p:ℝ) R C hR hC x y hx hy _ _
    (bestMove_spec _ _).1 (bestMove_spec _ _).1 hs (by exact_mod_cast hsp)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hp)
  rw [← score_cast]
  exact_mod_cast gate

theorem repair_bits {s : ℚ} {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    {S B X Y : ℕ} (hs : EndpointEncoding.Bits S s)
    (hR : ∀ i j, EndpointEncoding.Bits B (R i j)) (hC : ∀ i j, EndpointEncoding.Bits B (C i j))
    (hx : ∀ i, EndpointEncoding.Bits X (x i)) (hy : ∀ j, EndpointEncoding.Bits Y (y j)) :
    (∀ i, EndpointEncoding.Bits (ExitEncoding.outputExp m n S B X Y) ((repair s R C x y).1 i)) ∧
    (∀ j, EndpointEncoding.Bits (ExitEncoding.outputExp m n S B X Y) ((repair s R C x y).2 j)) :=
  ExitEncoding.corrected_bits hs hR hC hx hy _ _

theorem score_bits {p : ℚ} {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    {P B X Y : ℕ} (hp : EndpointEncoding.Bits P p)
    (hR : ∀ i j, EndpointEncoding.Bits B (R i j)) (hC : ∀ i j, EndpointEncoding.Bits B (C i j))
    (hx : ∀ i, EndpointEncoding.Bits X (x i)) (hy : ∀ j, EndpointEncoding.Bits Y (y j)) :
    EndpointEncoding.Bits (ExitEncoding.gateExp P (ExitEncoding.devExp m n B X Y)
      (ExitEncoding.devExp n m B Y X)) (score p R C x y) :=
  (ExitEncoding.gate_bits hp hp (ExitEncoding.dev_bits hR hx hy _)
    (ExitEncoding.dev_bits (M := swap C) (fun j i => hC i j) hy hx _)).1

private def passing (s : ℚ) (R C : Fin m → Fin n → ℚ) (q : Fin m → ℚ) : Finset (Fin n) :=
  Finset.univ.filter fun j => score s R C q (pureAt j) ≤ s

/-- Select the first passing pure column, including equality at the target. -/
def firstPure (s : ℚ) (R C : Fin m → Fin n → ℚ) (q : Fin m → ℚ) : Option (Fin n) :=
  let a := passing s R C q
  if h : a.Nonempty then some (a.min' h) else none

theorem firstPure_some {s : ℚ} {R C : Fin m → Fin n → ℚ} {q : Fin m → ℚ} {j : Fin n}
    (hj : firstPure s R C q = some j) :
    score s R C q (pureAt j) ≤ s ∧ ∀ k, score s R C q (pureAt k) ≤ s → j ≤ k := by
  dsimp only [firstPure] at hj
  split at hj
  next h =>
    have he := Option.some.inj hj
    subst j
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem (passing s R C q) h)).2,
      fun k hk => Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩
  next => contradiction

omit [Nonempty (Fin n)] in
private theorem pure_cast (j : Fin n) : lit (pureAt (F:=ℚ) j) = pureAt j := by
  funext k
  by_cases he : k=j <;> simp [he,lit,pureAt]

theorem firstPure_none_iff (s : ℚ) (R C : Fin m → Fin n → ℚ) (q : Fin m → ℚ) :
    firstPure s R C q = none ↔ ¬ ∃ j : Fin n,
      psi (s:ℝ) (rowRegret (table R) (lit q) (pureAt j))
        (colRegret (table C) (lit q) (pureAt j)) ≤ (s:ℝ) := by
  have hcol (j : Fin n) : score s R C q (pureAt j) ≤ s ↔
      psi (s:ℝ) (rowRegret (table R) (lit q) (pureAt j))
        (colRegret (table C) (lit q) (pureAt j)) ≤ (s:ℝ) := by
    rw [← pure_cast j,← score_cast]
    exact Rat.cast_le.symm
  have hn : (passing s R C q).Nonempty ↔
      ∃ j, psi (s:ℝ) (rowRegret (table R) (lit q) (pureAt j))
        (colRegret (table C) (lit q) (pureAt j)) ≤ (s:ℝ) := by
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,(hcol j).mp (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hcol j).mpr hj⟩⟩
  dsimp only [firstPure]
  by_cases h : (passing s R C q).Nonempty <;> simp [h, ←hn]

/-- A selected exact LP column has gate score at most the value returned by
that very same paired LP. -/
theorem primal_bound {p v : ℚ} {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    (z : EndpointSaddle (p:ℝ) (table R) (base (table R) (lit x)) (gap (table C) (lit x)))
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hy : z.y = lit y) (hv : z.value = (v:ℝ)) :
    score p R C x y ≤ v := by
  have H := (psi_le_iff_all_endpoint_rows (by exact_mod_cast hp : 0 ≤ (p:ℝ))
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hp')
    (table R) (table C) (lit x) z.y z.y_mix z.value).mpr z.primal
  rw [hy,hv,←score_cast] at H
  exact_mod_cast H

#print axioms repair_sound
#print axioms firstPure_none_iff
#print axioms primal_bound

end Feedback.DeterministicExit
