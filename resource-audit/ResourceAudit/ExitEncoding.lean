import Feedback.EndpointEncoding
import Feedback.RationalGateOutput

/-! Binary exponents for exact rational gate comparisons and the three
branches of the final best-response-mixing repair. -/
namespace Feedback.ExitEncoding
open EndpointEncoding AlgorithmExit
open scoped BigOperators
noncomputable section

def payExp (m X B : ℕ) := m*(X+B+1)

theorem pay_bits {m X B : ℕ} {x a : Fin m → ℚ}
    (hx : ∀ i, Bits X (x i)) (ha : ∀ i, Bits B (a i)) :
    Bits (payExp m X B) (pay x a) := fin_sum_bits (fun i => (hx i).mul (ha i))

def devExp (m n B X Y : ℕ) :=
  let u := payExp n Y B
  u + payExp m X u + 1

/-- Each pure deviation score includes both the pure-action payoff and the
entire bilinear product for the present mixed profile. -/
theorem dev_bits {m n B X Y : ℕ} {M : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    (hM : ∀ i j, Bits B (M i j)) (hx : ∀ i, Bits X (x i)) (hy : ∀ j, Bits Y (y j))
    (i : Fin m) : Bits (devExp m n B X Y) (dev M x y i) := by
  have h (k : Fin m) := pay_bits hy (hM k)
  exact (h i).sub (pay_bits hx h)

def weightExp (m n S B X Y : ℕ) :=
  S + (devExp m n B X Y + devExp n m B Y X)

def towardExp (W X : ℕ) := (W+X)+(W+1)+1

def outputExp (m n S B X Y : ℕ) := towardExp (weightExp m n S B X Y) (X+Y)

theorem pure_bits {m : ℕ} (i k : Fin m) : Bits 0 (pureAt (F := ℚ) i k) := by
  unfold pureAt
  split
  · exact EndpointEncoding.one
  · exact EndpointEncoding.zero

theorem toward_bits {m W X : ℕ} {w : ℚ} {x : Fin m → ℚ} (hw : Bits W w)
    (hx : ∀ i, Bits X (x i)) (i k : Fin m) : Bits (towardExp W X) (toward w x i k) := by
  have h1 : Bits (W+1) (1-w) := by simpa using EndpointEncoding.one.sub hw
  simpa only [toward, towardExp, Nat.add_zero] using
    (hw.mul (hx k)).add (h1.mul (pure_bits i k))

theorem repair_weight_bits {m n S B X Y : ℕ} {s : ℚ}
    {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    (hs : Bits S s) (hR : ∀ i j, Bits B (R i j)) (hC : ∀ i j, Bits B (C i j))
    (hx : ∀ i, Bits X (x i)) (hy : ∀ j, Bits Y (y j)) (i : Fin m) (j : Fin n) :
    Bits (weightExp m n S B X Y) (s/dev R x y i) ∧
      Bits (weightExp m n S B X Y) (s/dev (swap C) y x j) := by
  have hd := dev_bits hR hx hy i
  have hd' := dev_bits (M := swap C) (fun j i => hC i j) hy hx j
  constructor
  · exact (hs.div hd).mono (by unfold weightExp; omega)
  · exact (hs.div hd').mono (by unfold weightExp; omega)

/-- This uses the actual conditional correction; it covers the row repair,
the column repair and the identity branch, including threshold ties. -/
theorem corrected_bits {m n S B X Y : ℕ} {s : ℚ}
    {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    (hs : Bits S s) (hR : ∀ i j, Bits B (R i j)) (hC : ∀ i j, Bits B (C i j))
    (hx : ∀ i, Bits X (x i)) (hy : ∀ j, Bits Y (y j)) (i : Fin m) (j : Fin n) :
    (∀ k, Bits (outputExp m n S B X Y) ((corrected s R C x y i j).1 k)) ∧
    (∀ t, Bits (outputExp m n S B X Y) ((corrected s R C x y i j).2 t)) := by
  obtain ⟨rwgt, cwgt⟩ := repair_weight_bits hs hR hC hx hy i j
  have rx (k : Fin m) := (hx k).mono (show X ≤ X+Y by omega)
  have cy (t : Fin n) := (hy t).mono (show Y ≤ X+Y by omega)
  have small : X+Y ≤ outputExp m n S B X Y := by unfold outputExp towardExp; omega
  unfold corrected
  split
  · exact ⟨toward_bits rwgt rx i, fun t => (cy t).mono small⟩
  · split
    · exact ⟨fun k => (rx k).mono small, toward_bits cwgt cy j⟩
    · exact ⟨fun k => (rx k).mono small, fun t => (cy t).mono small⟩

def gateExp (P U V : ℕ) := (P+1+(U+V)) + (P+(U+V)) + 1

/-- Bounds for the weighted gate score and its rational comparison threshold.
The comparison is meaningful at the model's admissible weights, where 1-s>0. -/
theorem gate_bits {P S U V : ℕ} {p s a b : ℚ}
    (hp : Bits P p) (hs : Bits S s) (ha : Bits U a) (hb : Bits V b) :
    Bits (gateExp P U V) ((1-p)*max a b+p*min a b) ∧
      Bits ((S+(P+1))+(S+1)) (s*(1-p)/(1-s)) := by
  have h1 : Bits (P+1) (1-p) := by simpa using EndpointEncoding.one.sub hp
  have hs1 : Bits (S+1) (1-s) := by simpa using EndpointEncoding.one.sub hs
  have hA := ha.mono (show U ≤ U+V by omega)
  have hB := hb.mono (show V ≤ U+V by omega)
  have hm : Bits (U+V) (max a b) ∧ Bits (U+V) (min a b) := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h, min_eq_left h] using And.intro hB hA
    · simpa only [max_eq_left h, min_eq_right h] using And.intro hA hB
  exact ⟨(h1.mul hm.1).add (hp.mul hm.2), (hs.mul h1).div hs1⟩

open RationalGateOutput WeightedTest

/-- The rational score at any pair of maximizing pure actions computes
exactly the original real-valued gate, including equality at the threshold. -/
theorem actual_gate {m n S P B X Y : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    {s p : ℚ} {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    (hs : Bits S s) (hp : Bits P p) (hR : ∀ i j, Bits B (R i j)) (hC : ∀ i j, Bits B (C i j))
    (hx : ∀ i, Bits X (x i)) (hy : ∀ j, Bits Y (y j)) (i : Fin m) (j : Fin n)
    (hi : best R y i) (hj : best (swap C) x j) :
    let a := dev R x y i
    let b := dev (swap C) y x j
    let score := (1-p)*max a b+p*min a b
    let limit := s*(1-p)/(1-s)
    Bits (gateExp P (devExp m n B X Y) (devExp n m B Y X)) score ∧
    Bits ((S+(P+1))+(S+1)) limit ∧ (score ≤ limit ↔
      psi (p:ℝ) (rowRegret (table R) (lit x) (lit y)) (colRegret (table C) (lit x) (lit y))
        ≤ (s:ℝ)*(1-(p:ℝ))/(1-(s:ℝ))) := by
  dsimp only
  obtain ⟨bs, bt⟩ := gate_bits hp hs (dev_bits hR hx hy i)
    (dev_bits (M := swap C) (fun j i => hC i j) hy hx j)
  obtain ⟨ra, ca⟩ := regrets_at_best (table R) (table C) (lit x) (lit y)
    ((best_cast_iff R y i).mpr hi) ((best_cast_iff (swap C) x j).mpr hj)
  refine ⟨bs, bt, ?_⟩
  rw [ra, ca, show swap (table C) = table (swap C) from rfl, cast_dev, cast_dev]
  unfold psi
  exact_mod_cast (Iff.rfl : ((1-p)*max (dev R x y i) (dev (swap C) y x j) +
    p*min (dev R x y i) (dev (swap C) y x j) ≤ s*(1-p)/(1-s)) ↔ _)

/-- Coordinates of the very pair returned by the real repair, with its
choice of maximizing indices, are encoded by the same bounded rationals. -/
theorem repaired_pair_bits {m n S B X Y : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    {s : ℚ} {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} {y : Fin n → ℚ}
    (hs : Bits S s) (hR : ∀ i j, Bits B (R i j)) (hC : ∀ i j, Bits B (C i j))
    (hx : ∀ i, Bits X (x i)) (hy : ∀ j, Bits Y (y j)) :
    ∃ a : Fin m → ℚ, ∃ b : Fin n → ℚ,
      repairedPair (s:ℝ) (table R) (table C) (lit x) (lit y) = (lit a, lit b) ∧
      (∀ i, Bits (outputExp m n S B X Y) (a i)) ∧ (∀ j, Bits (outputExp m n S B X Y) (b j)) := by
  let i := Classical.choose (exists_best (table R) (lit y))
  let j := Classical.choose (exists_best (swap (table C)) (lit x))
  exact ⟨_,_,cast_corrected s R C x y i j, corrected_bits hs hR hC hx hy i j⟩

end
end Feedback.ExitEncoding


