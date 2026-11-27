import Feedback.RationalStage
import Mathlib.Data.Rat.Lemmas

/-! Binary sizes of the actual endpoint coefficients and the normalized dual
feedback. All estimates apply to exact rational arithmetic, before rounding. -/
namespace Feedback.EndpointEncoding
open scoped BigOperators
noncomputable section

/-- An exponent for a signed numerator and a nonzero signed denominator.
Reduction to lowest terms can only decrease their magnitudes. -/
def Bits (b : ℕ) (q : ℚ) : Prop :=
  ∃ N D : ℤ, D ≠ 0 ∧ |N| ≤ (2:ℤ)^b ∧ |D| ≤ (2:ℤ)^b ∧ q = (N:ℚ)/D

theorem of_canonical {b : ℕ} {q : ℚ}
    (h : |q.num| ≤ (2:ℤ)^b ∧ q.den ≤ 2^b) : Bits b q := by
  refine ⟨q.num, q.den, by exact_mod_cast q.den_ne_zero, h.1, ?_, ?_⟩
  · simp only [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast h.2
  · simpa using q.num_div_den.symm

theorem Bits.canonical {b : ℕ} {q : ℚ} (h : Bits b q) :
    |q.num| ≤ (2:ℤ)^b ∧ q.den ≤ 2^b := by
  obtain ⟨N,D,hD,hN,hM,hq⟩ := h
  obtain ⟨c,hu,hv⟩ := Rat.num_den_mk hD (hq.trans (Rat.divInt_eq_div N D).symm)
  have hc : c ≠ 0 := fun hc => hD (by simpa only [hc, zero_mul] using hv)
  have h1 : 1 ≤ |c| := by have := abs_pos.mpr hc; omega
  rw [hu, abs_mul] at hN
  rw [hv, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hM
  constructor
  · exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans hN
  · exact_mod_cast (le_mul_of_one_le_left (Int.natCast_nonneg q.den) h1).trans hM

theorem Bits.mono {b c : ℕ} {q : ℚ} (h : Bits b q) (hbc : b ≤ c) : Bits c q := by
  obtain ⟨N,D,hD,hN,hM,hq⟩ := h
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hbc
  exact ⟨N,D,hD,hN.trans hpow,hM.trans hpow,hq⟩

theorem zero : Bits 0 0 := ⟨0,1,by decide,by decide,by decide,by norm_num⟩

theorem one : Bits 0 1 := ⟨1,1,by decide,by decide,by decide,by norm_num⟩

theorem Bits.neg {a : ℕ} {q : ℚ} (h : Bits a q) : Bits a (-q) := by
  obtain ⟨N,D,hD,hN,hM,hq⟩ := h
  refine ⟨-N,D,hD,by simpa only [abs_neg] using hN,hM,?_⟩
  rw [hq, Int.cast_neg, neg_div]

theorem Bits.mul {a b : ℕ} {q r : ℚ} (hq : Bits a q) (hr : Bits b r) :
    Bits (a+b) (q*r) := by
  obtain ⟨N,D,hD,hN,hM,rfl⟩ := hq
  obtain ⟨U,V,hV,hU,hW,rfl⟩ := hr
  refine ⟨N*U,D*V,mul_ne_zero hD hV,?_,?_,?_⟩
  · rw [abs_mul,pow_add]
    exact mul_le_mul hN hU (abs_nonneg _) (by positivity)
  · rw [abs_mul,pow_add]
    exact mul_le_mul hM hW (abs_nonneg _) (by positivity)
  · push_cast; ring

theorem Bits.add {a b : ℕ} {q r : ℚ} (hq : Bits a q) (hr : Bits b r) :
    Bits (a+b+1) (q+r) := by
  obtain ⟨N,D,hD,hN,hM,rfl⟩ := hq
  obtain ⟨U,V,hV,hU,hW,rfl⟩ := hr
  refine ⟨N*V+D*U,D*V,mul_ne_zero hD hV,?_,?_,?_⟩
  · have left := mul_le_mul hN hW (abs_nonneg _) (by positivity)
    have right := mul_le_mul hM hU (abs_nonneg _) (by positivity)
    have sum := abs_add_le (N*V) (D*U)
    simp only [abs_mul] at sum
    rw [pow_succ, pow_add]
    linarith
  · rw [abs_mul, pow_succ, pow_add]
    have h := mul_le_mul hM hW (abs_nonneg _) (by positivity)
    linarith [show (0:ℤ) ≤ 2^a * 2^b by positivity]
  · push_cast
    have hd' : (D:ℚ) ≠ 0 := by exact_mod_cast hD
    have hv' : (V:ℚ) ≠ 0 := by exact_mod_cast hV
    field_simp

theorem Bits.sub {a b : ℕ} {q r : ℚ} (hq : Bits a q) (hr : Bits b r) :
    Bits (a+b+1) (q-r) := by simpa only [sub_eq_add_neg] using hq.add hr.neg

theorem Bits.inv {a : ℕ} {q : ℚ} (h : Bits a q) : Bits a q⁻¹ := by
  obtain ⟨N,D,hD,hN,hM,rfl⟩ := h
  by_cases hn : N = 0
  · subst N
    simpa using (zero.mono (Nat.zero_le a))
  · exact ⟨D,N,hn,hM,hN,by simp⟩

theorem Bits.div {a b : ℕ} {q r : ℚ} (hq : Bits a q) (hr : Bits b r) :
    Bits (a+b) (q/r) := by simpa only [div_eq_mul_inv] using hq.mul hr.inv

theorem sum_bits {ι : Type*} (s : Finset ι) {f : ι → ℚ} {b : ℕ}
    (h : ∀ i ∈ s, Bits b (f i)) : Bits (s.card*(b+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have p := (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    convert p using 1; ring

theorem fin_sum_bits {m b : ℕ} {f : Fin m → ℚ}
    (h : ∀ i, Bits b (f i)) : Bits (m*(b+1)) (∑ i, f i) := by
  simpa using sum_bits Finset.univ (fun i _ => h i)

def baseQ {m n : ℕ} (M : Fin m → Fin n → ℚ) (x : Fin m → ℚ) (j : Fin n) : ℚ :=
  ∑ i, x i * M i j

def baseExp (m B X : ℕ) := m*(X+B+1)

def rawExp (m P B X : ℕ) :=
  let W := baseExp m B X
  (P+1+(B+W+1)) + (P+1+(W+W+1)) + 1

theorem base_bits {m n B X : ℕ} {M : Fin m → Fin n → ℚ} {x : Fin m → ℚ}
    (hM : ∀ i j, Bits B (M i j)) (hx : ∀ i, Bits X (x i)) (j : Fin n) :
    Bits (baseExp m B X) (baseQ M x j) :=
  fin_sum_bits (fun i => (hx i).mul (hM i j))

/-- A best column is selected by comparing already computed rational base
payoffs. The size bound is uniform over all columns, hence also over ties. -/
theorem raw_endpoint_bits {m n P B X : ℕ} {R C : Fin m → Fin n → ℚ}
    {p : ℚ} {x : Fin m → ℚ} (hp : Bits P p) (hR : ∀ i j, Bits B (R i j))
    (hC : ∀ i j, Bits B (C i j)) (hx : ∀ i, Bits X (x i)) (best : Fin n)
    (k : Fin m ⊕ Fin m) (j : Fin n) : Bits (rawExp m P B X)
    (RationalStage.endpoint p R (baseQ R x) (fun t => baseQ C x best-baseQ C x t) k j) := by
  have h1 : Bits (P+1) (1-p) := by simpa using one.sub hp
  have h2 : Bits (P+1) p := hp.mono (by omega)
  have gap := (base_bits hC hx best).sub (base_bits hC hx j)
  cases k with
  | inl i => exact (h1.mul ((hR i j).sub (base_bits hR hx j))).add (h2.mul gap)
  | inr i => exact (h2.mul ((hR i j).sub (base_bits hR hx j))).add (h1.mul gap)

/-- The rational array just bounded embeds to the actual endpoint matrix
using the maximum appearing in the original column regret. -/
theorem raw_endpoint_real {m n : ℕ} [Nonempty (Fin n)]
    (p : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :
    ∃ best : Fin n, (∀ j, baseQ C x j ≤ baseQ C x best) ∧
    ∀ k j, (RationalStage.endpoint p R (baseQ R x)
      (fun t => baseQ C x best-baseQ C x t) k j : ℝ) =
      endpointMatrix (p:ℝ) (RationalStage.castMatrix R)
        (WeightedTest.base (RationalStage.castMatrix R) (fun i => (x i:ℝ)))
        (WeightedTest.gap (RationalStage.castMatrix C) (fun i => (x i:ℝ))) k j := by
  have hb (M : Fin m → Fin n → ℚ) (j : Fin n) : (baseQ M x j : ℝ) =
      WeightedTest.base (RationalStage.castMatrix M) (fun i => (x i:ℝ)) j := by
    simp [baseQ, WeightedTest.base, rowPay, RationalStage.castMatrix]
  obtain ⟨j₀,hj⟩ := WeightedTest.top_attained (WeightedTest.base
    (RationalStage.castMatrix C) (fun i => (x i:ℝ)))
  refine ⟨j₀, ?_, ?_⟩
  · intro j
    have H := WeightedTest.le_top (WeightedTest.base
      (RationalStage.castMatrix C) (fun i => (x i:ℝ))) j
    rw [hj, ← hb, ← hb] at H
    exact_mod_cast H
  · intro k j
    rw [RationalStage.endpoint_cast]
    have hg (t : Fin n) : ((baseQ C x j₀-baseQ C x t : ℚ) : ℝ) =
        WeightedTest.gap (RationalStage.castMatrix C) (fun i => (x i:ℝ)) t := by
      rw [Rat.cast_sub, hb, hb, WeightedTest.gap, hj]
    simp_rw [hb, hg]
    rfl

/-- Compute the finite column maximum in rational arithmetic. -/
def maxBaseQ {m n : ℕ} [Nonempty (Fin n)]
    (C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (baseQ C x)

/-- The actual rational array sent to the saddle subroutine. -/
def rawMatrix {m n : ℕ} [Nonempty (Fin n)]
    (p : ℚ) (R C : Fin m → Fin n → ℚ) (x : Fin m → ℚ) :=
  RationalStage.endpoint p R (baseQ R x) (fun j => maxBaseQ C x - baseQ C x j)

theorem raw_matrix_encoding {m n P B X : ℕ} [Nonempty (Fin n)]
    {p : ℚ} {R C : Fin m → Fin n → ℚ} {x : Fin m → ℚ} (hp : Bits P p)
    (hR : ∀ i j, Bits B (R i j)) (hC : ∀ i j, Bits B (C i j)) (hx : ∀ i, Bits X (x i))
    (k : Fin m ⊕ Fin m) (j : Fin n) :
    Bits (rawExp m P B X) (rawMatrix p R C x k j) ∧
      (rawMatrix p R C x k j : ℝ) = endpointMatrix (p:ℝ) (RationalStage.castMatrix R)
        (WeightedTest.base (RationalStage.castMatrix R) (fun i => (x i:ℝ)))
        (WeightedTest.gap (RationalStage.castMatrix C) (fun i => (x i:ℝ))) k j := by
  obtain ⟨best, hb, he⟩ := raw_endpoint_real p R C x
  have hm : maxBaseQ C x = baseQ C x best := le_antisymm
    (Finset.sup'_le _ _ (fun i _ => hb i)) (Finset.le_sup' _ (Finset.mem_univ best))
  simpa only [rawMatrix, hm] using And.intro (raw_endpoint_bits hp hR hC hx best k j) (he k j)

def mixExp (P Y : ℕ) := (P+1+Y)+(P+1+Y)+1

def feedbackExp (m P Y : ℕ) :=
  mixExp P Y + (m*(mixExp P Y + 1)+1)

/-- The row passed to the second LP is the exact normalized dual from the
first LP. The bound includes division by the aggregate residual mass. -/
theorem feedback_bits {m n P Y : ℕ} {p : ℚ} {R : Fin m → Fin n → ℚ} {b g : Fin n → ℚ}
    (z : RationalStage.Saddle (RationalStage.endpoint p R b g))
    (hp : Bits P p) (hz : ∀ k, Bits Y (z.x k)) (i : Fin m) :
    Bits (feedbackExp m P Y) (RationalStage.feedback z i) := by
  have h1 : Bits (P+1) (1-p) := by simpa using one.sub hp
  have h2 : Bits (P+1) p := hp.mono (by omega)
  have term (j : Fin m) : Bits (mixExp P Y)
      (p*z.x (.inl j)+(1-p)*z.x (.inr j)) := (h2.mul (hz _)).add (h1.mul (hz _))
  have numer : Bits (mixExp P Y) ((1-p)*z.x (.inl i)+p*z.x (.inr i)) :=
    (h1.mul (hz _)).add (h2.mul (hz _))
  simpa only [RationalStage.feedback, feedbackExp, Nat.zero_add] using
    numer.div (one.sub (fin_sum_bits term))

end
end Feedback.EndpointEncoding


