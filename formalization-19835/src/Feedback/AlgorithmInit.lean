import Feedback.Minimax
import Feedback.Model

/-! The two security LPs in the initialization of the published algorithm.
The arguments allow arbitrary nonempty finite rectangular games. -/

noncomputable section
open scoped BigOperators

namespace Feedback.AlgorithmInit

variable {m n : ℕ}

def transpose (M : Fin m → Fin n → ℝ) : Fin n → Fin m → ℝ := fun j i => M i j

/-- Both players' inequalities against every pure deviation, with each
expected payoff written as a convex combination over that player's actions. -/
def RegretsLE (s : ℝ) (R C : Fin m → Fin n → ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ i, rowPay y (R i) - rowPay x (fun k => rowPay y (R k)) ≤ s) ∧
  (∀ j, rowPay x (fun i => C i j) - rowPay y (fun k => rowPay x (fun i => C i k)) ≤ s)

theorem regrets_swap {s : ℝ} {R C : Fin m → Fin n → ℝ}
    {x : Fin m → ℝ} {y : Fin n → ℝ} :
    RegretsLE s (transpose C) (transpose R) y x ↔ RegretsLE s R C x y :=
  ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.2,h.1⟩⟩

/-- One zero-sum saddle with its two security inequalities. -/
structure Security (M : Fin m → Fin n → ℝ) where
  maxStrategy : Fin m → ℝ
  minStrategy : Fin n → ℝ
  value : ℝ
  maxMix : isRowMix maxStrategy
  minMix : isRowMix minStrategy
  minBound : ∀ i, rowPay minStrategy (M i) ≤ value
  maxBound : ∀ j, value ≤ rowPay maxStrategy (fun i => M i j)

theorem security_exists [Nonempty (Fin m)] [Nonempty (Fin n)] (M : Fin m → Fin n → ℝ) :
    Nonempty (Security M) := by
  obtain ⟨x, hx, y, hy, v, hmin, hmax⟩ := Minimax.exists_saddle M
  exact ⟨⟨x, y, v, hx, hy, fun i => by simpa [rowPay, mul_comm] using hmin i, hmax⟩⟩

private theorem pay_nonnegative {k : ℕ} {x z : Fin k → ℝ}
    (hx : isRowMix x) (hz : ∀ i, 0 ≤ z i) : 0 ≤ rowPay x z :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hx.1 i) (hz i))

/-- When both security values are low, the minimizers of the *other*
player's payoff matrix form the returned strategy pair. -/
theorem low_values {s : ℝ} {R C : Fin m → Fin n → ℝ}
    (r : Security R) (c : Security (transpose C))
    (hR : ∀ i j, 0 ≤ R i j) (hC : ∀ i j, 0 ≤ C i j)
    (hr : r.value ≤ s) (hc : c.value ≤ s) :
    isRowMix c.minStrategy ∧ isRowMix r.minStrategy ∧
      RegretsLE s R C c.minStrategy r.minStrategy := by
  have hpR := pay_nonnegative c.minMix (fun i => pay_nonnegative r.minMix (hR i))
  have hpC := pay_nonnegative r.minMix
    (fun j => pay_nonnegative c.minMix (fun i => hC i j))
  exact ⟨c.minMix, r.minMix,
    fun i => (sub_le_self _ hpR).trans ((r.minBound i).trans hr),
    fun j => (sub_le_self _ hpC).trans ((c.minBound j).trans hc)⟩

/-- Trichotomy for any choices returned by the two security LPs. The first
case exits; the other cases choose the higher-value security strategy as
anchor, after transposition in the last case. -/
theorem security_cases {s : ℝ} {R C : Fin m → Fin n → ℝ}
    (r : Security R) (c : Security (transpose C))
    (hR : ∀ i j, 0 ≤ R i j) (hC : ∀ i j, 0 ≤ C i j) :
    (r.value ≤ s ∧ c.value ≤ s ∧ isRowMix c.minStrategy ∧ isRowMix r.minStrategy ∧
      RegretsLE s R C c.minStrategy r.minStrategy) ∨
    (c.value ≤ r.value ∧ s < r.value ∧ isRowMix r.maxStrategy ∧
      ∀ j, r.value ≤ rowPay r.maxStrategy (fun i => R i j)) ∨
    (r.value < c.value ∧ s < c.value ∧ isRowMix c.maxStrategy ∧
      ∀ i, c.value ≤ rowPay c.maxStrategy (C i)) := by
  by_cases hc : c.value ≤ r.value
  · by_cases hr : r.value ≤ s
    · exact Or.inl ⟨hr, hc.trans hr, low_values r c hR hC hr (hc.trans hr)⟩
    · exact Or.inr (Or.inl ⟨hc, lt_of_not_ge hr, r.maxMix, r.maxBound⟩)
  · have hlt := lt_of_not_ge hc
    by_cases hl : c.value ≤ s
    · exact Or.inl ⟨hlt.le.trans hl, hl, low_values r c hR hC (hlt.le.trans hl) hl⟩
    · exact Or.inr (Or.inr ⟨hlt, lt_of_not_ge hl, c.maxMix, c.maxBound⟩)

#print axioms security_exists
#print axioms security_cases
#print axioms regrets_swap

end Feedback.AlgorithmInit
