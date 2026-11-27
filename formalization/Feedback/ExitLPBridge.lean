import Feedback.Saddle

/-! # The scalar regrets tested by the two fixed-row linear programs

Expand each endpoint row at the actual primal optimizer of the finite
rectangular matrix LP. A pure row deviation and a best column deviation
give the two affine combinations of regrets used by the paper. The
reference threshold implies both target inequalities whenever both
deviations are nonnegative, in particular for a pair of best responses.
-/
noncomputable section
open scoped BigOperators

namespace Feedback.ExitLP

variable {m n : ℕ}

def rowDeviation (R : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (i : Fin m) : ℝ :=
  rowPay y (R i) - rowPay x (fun k => rowPay y (R k))

def colDeviation (C : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  rowPay x (fun i => C i j) - rowPay y (fun k => rowPay x (fun i => C i k))

private theorem pay_swap (M : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    rowPay y (fun j => rowPay x (fun i => M i j)) = rowPay x (fun i => rowPay y (M i)) := by
  simp only [rowPay, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

private theorem pay_le_best {d : ℕ} (a x : Fin d → ℝ) (hx : isRowMix x) (i : Fin d)
    (hi : ∀ k, a k ≤ a i) : rowPay x a ≤ a i := by
  calc
    _ ≤ ∑ k, x k * a i := Finset.sum_le_sum (fun k _ =>
      mul_le_mul_of_nonneg_left (hi k) (hx.1 k))
    _ = _ := by rw [← Finset.sum_mul, hx.2, one_mul]

theorem nonnegative_regrets (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ)
    (y : Fin n → ℝ) (i : Fin m) (j : Fin n) (hx : isRowMix x) (hy : isRowMix y)
    (hi : ∀ k, rowPay y (R k) ≤ rowPay y (R i))
    (hj : ∀ k, rowPay x (fun a => C a k) ≤ rowPay x (fun a => C a j)) :
    0 ≤ rowDeviation R x y i ∧ 0 ≤ colDeviation C x y j :=
  ⟨sub_nonneg.mpr (pay_le_best _ x hx i hi), sub_nonneg.mpr (pay_le_best _ y hy j hj)⟩

private theorem scalarize (p q : ℝ) (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ)
    (y : Fin n → ℝ) (i : Fin m) (j : Fin n) (hy : isRowMix y) :
    (∑ k, (p * (R i k - rowPay x (fun a => R a k)) +
      q * (rowPay x (fun a => C a j) - rowPay x (fun a => C a k))) * y k) =
      p * rowDeviation R x y i + q * colDeviation C x y j := by
  let base := fun k => rowPay x (fun a => R a k)
  let gain := fun k => rowPay x (fun a => C a k)
  calc
    _ = ∑ k, (p*(y k * R i k) - p*(y k * base k) +
      (q*((y k)*gain j) - q*((y k)*gain k))) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [base, gain]
        ring
    _ = p * (rowPay y (R i) - rowPay y base) + q * (gain j - rowPay y gain) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [← Finset.sum_mul, hy.2, one_mul]
        unfold rowPay
        ring
    _ = _ := by rw [show rowPay y base = _ from pay_swap R x y]; rfl

/-- Every endpoint pair obeys the value bound. At a best row and best
column the two deviations are exactly the two unilateral regrets. -/
theorem saddle_endpoints {p b : ℝ} (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ)
    (j : Fin n) (sol : EndpointSaddle p R (fun k => rowPay x (fun a => R a k))
      (fun k => rowPay x (fun a => C a j) - rowPay x (fun a => C a k)))
    (i : Fin m) (hv : sol.value ≤ b) :
    (1-p)*rowDeviation R x sol.y i + p*colDeviation C x sol.y j ≤ b ∧
      p*rowDeviation R x sol.y i + (1-p)*colDeviation C x sol.y j ≤ b := by
  constructor
  · rw [← scalarize (1-p) p R C x sol.y i j sol.y_mix]
    exact (sol.primal (.inl i)).trans hv
  · rw [← scalarize p (1-p) R C x sol.y i j sol.y_mix]
    exact (sol.primal (.inr i)).trans hv

/-- The weighted-max expression in the pure-column gate tests exactly the
same two scalar endpoints as the fixed-row programs. -/
theorem weighted_max_iff {p a b t : ℝ} (hp : p ≤ 1/2) :
    (1-p)*max a b + p*min a b ≤ t ↔
    (1-p)*a+p*b ≤ t ∧ p*a+(1-p)*b ≤ t := by
  have hw : 0 ≤ 1-2*p := by linarith
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    constructor
    · intro ht
      constructor
      · nlinarith only [ht, mul_nonneg hw (sub_nonneg.mpr h)]
      · linarith only [ht]
    · exact fun ht => by linarith only [ht.2]
  · rw [max_eq_left h, min_eq_right h]
    constructor
    · intro ht
      exact ⟨ht, by nlinarith only [ht, mul_nonneg hw (sub_nonneg.mpr h)]⟩
    · exact fun ht => ht.1

/-- The objective at any trial column strategy is the weighted maximum
of the two true regrets. This identifies the feasibility predicate even
when the LP is specified by its endpoint constraints. -/
theorem primal_iff_weighted {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (R C : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (i : Fin m) (j : Fin n) (hy : isRowMix y)
    (hi : ∀ k, rowPay y (R k) ≤ rowPay y (R i)) :
    (∀ k : Fin m ⊕ Fin m, ∑ l, endpointMatrix p R (fun k => rowPay x (fun a => R a k))
      (fun k => rowPay x (fun a => C a j) - rowPay x (fun a => C a k)) k l * y l ≤ t) ↔
    (1-p)*max (rowDeviation R x y i) (colDeviation C x y j) +
      p*min (rowDeviation R x y i) (colDeviation C x y j) ≤ t := by
  rw [weighted_max_iff hp']
  constructor
  · intro h
    exact ⟨(scalarize (1-p) p R C x y i j hy) ▸ h (.inl i),
      (scalarize p (1-p) R C x y i j hy) ▸ h (.inr i)⟩
  · rintro ⟨hl,hu⟩ (k|k)
    · change (∑ l, ((1-p) * (R k l - _) + p * (_ - _)) * y l) ≤ t
      rw [scalarize (1-p) p R C x y k j hy]
      have hki : rowDeviation R x y k ≤ rowDeviation R x y i := sub_le_sub_right (hi k) _
      exact (add_le_add (mul_le_mul_of_nonneg_left hki (by linarith : 0 ≤ 1-p)) le_rfl).trans hl
    · change (∑ l, (p * (R k l - _) + (1-p) * (_ - _)) * y l) ≤ t
      rw [scalarize p (1-p) R C x y k j hy]
      have hki : rowDeviation R x y k ≤ rowDeviation R x y i := sub_le_sub_right (hi k) _
      exact (add_le_add (mul_le_mul_of_nonneg_left hki hp) le_rfl).trans hu

/-- Comparing the two endpoints separately eliminates an ordering
case split between the two regrets. -/
theorem transfer_endpoints {s r a b : ℝ} (hsr : s ≤ r) (hr : r ≤ 1/2)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1-r)*a+r*b ≤ s*(1-r)/(1-s) ∧ r*a+(1-r)*b ≤ s*(1-r)/(1-s)) :
    (1-s)*a+s*b ≤ s ∧ s*a+(1-s)*b ≤ s := by
  have hs' : 0 < 1-s := by linarith
  have hr' : 0 < 1-r := by linarith
  constructor
  · apply le_of_mul_le_mul_right (a := 1-r) _ hr'
    nlinarith only [(le_div_iff₀ hs').mp h.1, mul_nonneg (sub_nonneg.mpr hsr) hb]
  · apply le_of_mul_le_mul_right (a := 1-r) _ hr'
    nlinarith only [(le_div_iff₀ hs').mp h.2, mul_nonneg (sub_nonneg.mpr hsr) ha]

end Feedback.ExitLP
