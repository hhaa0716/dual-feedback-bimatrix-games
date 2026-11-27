import Mathlib.Tactic

/-!
Finite simplex and LP certificates used by the scalar cross-round argument.
An LP certificate is a feasible distribution on the two endpoint rows with
score above the test threshold on each pure column. No tie-breaking property
is needed. Existence of such a certificate for a failed primal problem is
the finite LP duality step (Cogentic, Lemma 2.3(b)).
-/
noncomputable section
open scoped BigOperators

namespace Feedback

def isRowMix {m : ℕ} (x : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def rowPay {m : ℕ} (x a : Fin m → ℝ) : ℝ := ∑ i, x i * a i

def mixRows {m : ℕ} (p : ℝ) (x q : Fin m → ℝ) : Fin m → ℝ :=
  fun i => (1-p)*x i + p*q i

def anchoredRows {m K : ℕ} (anchor : Fin m → ℝ)
    (branch : Fin K → Fin m → ℝ) : Fin m → ℝ :=
  fun i => anchor i / 4 + (3 / (4 * (K : ℝ))) * ∑ k, branch k i

theorem rowPay_bounds {m : ℕ} (x a : Fin m → ℝ) (hx : isRowMix x)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) : 0 ≤ rowPay x a ∧ rowPay x a ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx.1 i) (ha i).1)
  · calc
      rowPay x a ≤ ∑ i, x i * 1 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i).2 (hx.1 i))
      _ = 1 := by simpa using hx.2

theorem rowPay_mixture {m : ℕ} (p : ℝ) (x q a : Fin m → ℝ) :
    rowPay (mixRows p x q) a = (1-p)*rowPay x a + p*rowPay q a := by
  unfold rowPay mixRows
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem rowMix_mixture {m : ℕ} (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    {x q : Fin m → ℝ} (hx : isRowMix x) (hq : isRowMix q) : isRowMix (mixRows p x q) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (hx.1 i)) (mul_nonneg hp.1 (hq.1 i))
  · simp only [mixRows, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hq.2]
    ring

theorem rowPay_anchor {m K : ℕ} (anchor a : Fin m → ℝ)
    (branch : Fin K → Fin m → ℝ) :
    rowPay (anchoredRows anchor branch) a =
      rowPay anchor a / 4 + 3 / (4*(K:ℝ)) * ∑ k, rowPay (branch k) a := by
  unfold anchoredRows rowPay
  simp_rw [add_mul, mul_assoc, Finset.sum_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · rw [Finset.sum_comm]

theorem rowMix_anchor {m K : ℕ} (hK : 0 < K) {anchor : Fin m → ℝ}
    {branch : Fin K → Fin m → ℝ} (ha : isRowMix anchor) (hb : ∀ k, isRowMix (branch k)) :
    isRowMix (anchoredRows anchor branch) := by
  constructor
  · intro i
    exact add_nonneg (div_nonneg (ha.1 i) (by norm_num))
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => (hb k).1 i)))
  · unfold anchoredRows
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm, ha.2]
    simp_rw [fun k => (hb k).2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h : (K:ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Projection of any normalized rounding within the coordinate bound of
Cogentic's Lemma 2.1. Centering each payoff at 1/2 gains the factor of two. -/
theorem rowPay_round {m : ℕ} (y z a : Fin m → ℝ) (D : ℝ) (hD : 0 < D)
    (hy : isRowMix y) (hz : isRowMix z) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (he : ∀ i, |y i-z i| ≤ 1/D) :
    |rowPay y a - rowPay z a| ≤ (m:ℝ)/(2*D) := by
  have hs : ∑ i, (y i-z i) = 0 := by rw [Finset.sum_sub_distrib, hy.2, hz.2, sub_self]
  have hh : rowPay y a - rowPay z a = ∑ i, (y i-z i)*(a i-1/2) := by
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hy.2, hz.2]
    unfold rowPay
    ring
  rw [hh]
  calc
    _ ≤ ∑ i, |(y i - z i) * (a i - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, (1/D)*(1/2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (he i) (abs_le.mpr ⟨by linarith [(ha i).1],by linarith [(ha i).2]⟩)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

theorem rowPay_roundStep {m : ℕ} {p D : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hD : 0 < D)
    (y x q a : Fin m → ℝ) (hy : isRowMix y) (hx : isRowMix x) (hq : isRowMix q)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (he : ∀ i, |y i - mixRows p x q i| ≤ 1/D) :
    |rowPay y a - ((1-p)*rowPay x a + p*rowPay q a)| ≤ (m:ℝ)/(2*D) := by
  rw [← rowPay_mixture]
  exact rowPay_round y _ a D hD hy (rowMix_mixture p hp hx hq) ha he

/-- Weights on (row, low endpoint) and (row, high endpoint) of the dual LP. -/
structure DualWeights (m : ℕ) where
  low : Fin m → ℝ
  high : Fin m → ℝ
  low_nonneg : ∀ i, 0 ≤ low i
  high_nonneg : ∀ i, 0 ≤ high i
  mass : ∑ i, (low i + high i) = 1

def dualWeight {m : ℕ} (p : ℝ) (π : DualWeights m) : ℝ :=
  ∑ i, (p*π.low i + (1-p)*π.high i)

def parentMass {m : ℕ} (p : ℝ) (π : DualWeights m) (i : Fin m) : ℝ :=
  (1-p)*π.low i + p*π.high i

def feedbackRow {m : ℕ} (p : ℝ) (π : DualWeights m) : Fin m → ℝ :=
  fun i => parentMass p π i / (1-dualWeight p π)

def dualScore {m : ℕ} (p : ℝ) (π : DualWeights m) (a : Fin m → ℝ)
    (base gap : ℝ) : ℝ :=
  ∑ i, (π.low i * ((1-p)*(a i-base) + p*gap)
       + π.high i * (p*(a i-base) + (1-p)*gap))

theorem dualWeight_bounds {m : ℕ} (p : ℝ) (π : DualWeights m) (hp : p ≤ 1/2) :
    p ≤ dualWeight p π ∧ dualWeight p π ≤ 1-p := by
  have ht : p ≤ 1-p := by linarith
  constructor
  · calc
      p = ∑ i, p*(π.low i+π.high i) := by rw [← Finset.mul_sum, π.mass, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        rw [mul_add]
        exact add_le_add_right (mul_le_mul_of_nonneg_right ht (π.high_nonneg i)) _)
  · calc
      _ ≤ ∑ i, (1-p)*(π.low i+π.high i) := Finset.sum_le_sum (fun i _ => by
        rw [mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_right ht (π.low_nonneg i)) _)
      _ = 1-p := by rw [← Finset.mul_sum, π.mass, mul_one]

theorem dual_slope_lower {m : ℕ} (p : ℝ) (π : DualWeights m) (hp0 : 0 < p)
    (hp1 : p ≤ 1/2) : p/(1-p) ≤ dualWeight p π/(1-dualWeight p π) := by
  obtain ⟨hl,hu⟩ := dualWeight_bounds p π hp1
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

theorem parent_mass_eq {m : ℕ} (p : ℝ) (π : DualWeights m) :
    ∑ i, parentMass p π i = 1 - dualWeight p π := by
  apply eq_sub_of_add_eq
  rw [dualWeight, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (π.low i + π.high i) := Finset.sum_congr rfl
      (fun i _ => by dsimp [parentMass]; ring)
    _ = 1 := π.mass

theorem feedbackRow_mix {m : ℕ} (p : ℝ) (π : DualWeights m) (hp0 : 0 < p)
    (hp1 : p ≤ 1/2) : isRowMix (feedbackRow p π) := by
  have h := (dualWeight_bounds p π hp1).2
  have hd : 0 < 1-dualWeight p π := by linarith
  constructor
  · intro i
    exact div_nonneg (add_nonneg
      (mul_nonneg (by linarith) (π.low_nonneg i)) (mul_nonneg hp0.le (π.high_nonneg i))) hd.le
  · simp only [feedbackRow, ← Finset.sum_div, parent_mass_eq, div_self hd.ne']

theorem dualScore_eq {m : ℕ} (p : ℝ) (π : DualWeights m) (a : Fin m → ℝ)
    (base gap : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1/2) :
    dualScore p π a base gap = (1-dualWeight p π)*(rowPay (feedbackRow p π) a-base)
                                 + dualWeight p π*gap := by
  have h := (dualWeight_bounds p π hp1).2
  have hd : 1-dualWeight p π ≠ 0 := by linarith
  have hval : (1-dualWeight p π)*rowPay (feedbackRow p π) a = ∑ i, parentMass p π i*a i := by
    rw [rowPay, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [feedbackRow]; field_simp)
  calc
    dualScore p π a base gap = ∑ i, ((parentMass p π i*a i - parentMass p π i*base)
        + (p*π.low i + (1-p)*π.high i)*gap) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [parentMass]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, parent_mass_eq, mul_sub, hval, dualWeight]

/-- For each column, the first LP's certificate gives the raw slope inequality. -/
theorem dual_separation {m : ℕ} (s : ℝ) (π : DualWeights m) (x a : Fin m → ℝ)
    (D : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1/2)
    (hcert : s < dualScore s π a (rowPay x a) D) :
    s*(1+dualWeight s π/(1-dualWeight s π)) <
      rowPay (feedbackRow s π) a - rowPay x a + (dualWeight s π/(1-dualWeight s π))*D := by
  rw [dualScore_eq s π a _ _ hs0 hs1] at hcert
  have h := (dualWeight_bounds s π hs1).2
  have hd : 0 < 1-dualWeight s π := by linarith
  apply lt_of_mul_lt_mul_right (a := 1-dualWeight s π) _ hd.le
  field_simp
  linarith

/-- A second dual certificate gives a common half-plane for every column. The
same η = dualWeight r π is used before the column variable is chosen. -/
theorem dual_halfplane {m n : ℕ} (r b : ℝ) (π : DualWeights m) (x : Fin m → ℝ)
    (R C : Fin m → Fin n → ℝ) (best : Fin n)
    (hr0 : 0 < r) (hr1 : r ≤ 1/2) (hx : isRowMix x)
    (hR : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1) (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (hcert : ∀ j, b < dualScore r π (fun i => R i j) (rowPay x (fun i => R i j))
       (rowPay x (fun i => C i best) - rowPay x (fun i => C i j))) :
    ∀ j, (1-dualWeight r π)*rowPay x (fun i => R i j)
       + dualWeight r π*rowPay x (fun i => C i j) < 1-b := by
  intro j
  have hs := hcert j
  rw [dualScore_eq r π _ _ _ hr0 hr1] at hs
  obtain ⟨hl,hu⟩ := dualWeight_bounds r π hr1
  have hp := (rowPay_bounds _ _ (feedbackRow_mix r π hr0 hr1) (fun i => hR i j)).2
  have hq := (rowPay_bounds x _ hx (fun i => hC i best)).2
  have ha := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1-dualWeight r π by linarith)
  have hb := mul_le_mul_of_nonneg_left hq (show 0 ≤ dualWeight r π by linarith)
  linarith

end Feedback
