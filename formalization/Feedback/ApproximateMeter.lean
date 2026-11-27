import Feedback.ApproximateMeterSum

/-! Executable integer prices for the additive LP oracle. Each column first
materializes its products, then sums those stored values. The reported ticks
include both passes. -/

namespace Feedback.ApproximateMeter
open ApproximatePrimitives
open scoped BigOperators

private def products {m n : ℕ} (g : Fin m → Fin n → ℤ) (w : Vector ℤ m) (j : Fin n) :=
  vector (fun i : Fin m => op .mul w[i] (g i j))

private theorem product_value {m n : ℕ} (g : Fin m → Fin n → ℤ) (w : Vector ℤ m)
    (j : Fin n) (i : Fin m) : (products g w j).value[i] = w[i]*g i j := by
  exact vector_value (fun k : Fin m => op .mul w[k] (g k j)) i

private def dot {m n : ℕ} (g : Fin m → Fin n → ℤ) (w : Vector ℤ m) (j : Fin n) : Charged ℤ :=
  let xs := products g w j
  let total := sum xs.value
  ⟨total.value, xs.ticks + total.ticks⟩

def dots {m n : ℕ} (g : Fin m → Fin n → ℤ) (w : Vector ℤ m) : Charged (Vector ℤ n) :=
  vector (dot g w)

theorem dots_value {m n : ℕ} (g : Fin m → Fin n → ℤ) (w : Vector ℤ m) (j : Fin n) :
    (dots g w).value[j] = ∑ i : Fin m, w[i]*g i j := by
  rw [dots, vector_value]
  change (sum (products g w j).value).value = _
  simp only [sum_value, product_value]

theorem dots_ticks {m n : ℕ} (g : Fin m → Fin n → ℤ) (w : Vector ℤ m) (B : ℕ)
    (g_nonneg : ∀ i j, 0 ≤ g i j) (w_nonneg : ∀ i : Fin m, 0 ≤ w[i])
    (g_bits : ∀ i j, |g i j| ≤ (2:ℤ)^B) (w_bits : ∀ i : Fin m, |w[i]| ≤ (2:ℤ)^B)
    (col_total : ∀ j, (∑ i : Fin m, w[i]*g i j) ≤ (2:ℤ)^B) :
    (dots g w).ticks ≤ 2*m*n*(B+2)^2 := by
  have hdot (j : Fin n) : (dot g w j).ticks ≤ 2*m*(B+2)^2 := by
    have hmul : (products g w j).ticks ≤ m*(B+2)^2 :=
      vector_ticks_le (fun i : Fin m => op .mul w[i] (g i j)) ((B+2)^2)
        (fun i => costBound_of_abs .mul _ _ B (w_bits i) (g_bits i j))
    have hsum := sum_ticks (products g w j).value B
      (fun i => (product_value g w j i).symm ▸ mul_nonneg (w_nonneg i) (g_nonneg i j))
      (by simpa only [product_value] using col_total j)
    change (products g w j).ticks + (sum (products g w j).value).ticks ≤ _
    calc
      _ ≤ m*(B+2)^2 + m*(B+2)^2 := Nat.add_le_add hmul hsum
      _ = _ := by ring
  exact (vector_ticks_le (dot g w) (2*m*(B+2)^2) hdot).trans_eq (by ring)

end Feedback.ApproximateMeter
