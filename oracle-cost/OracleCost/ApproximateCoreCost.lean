import OracleCost.ApproximatePrepareCost
import OracleCost.ApproximateStoreCost

/-! Total primitive bit charges for one-pass approximate matrix-game execution.
The bound uses the true input widths of every dynamically reached cached
operation. The explicit polynomial also bounds the clock for larger listed
dimensions at the same fixed approximation parameter. -/

namespace Feedback.ApproximateRoundMeter
open ApproximateCache
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem round_ticks (g : Fin m → Fin n → ℤ) {c : Cache m n} {K B : ℕ}
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (h : Within c K B) :
    (round g c).ticks ≤ (2*m*n+8*m+5*n+3)*(3*B+6)^2 := by
  change (prepare g c.scores).ticks + (store g c (prepare g c.scores).value).ticks ≤ _
  calc
    _ ≤ _ := Nat.add_le_add (prepare_ticks g hg h) (store_ticks g hg h)
    _ = _ := by ring

theorem execute_ticks (g : Fin m → Fin n → ℤ) {K : ℕ}
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (T : ℕ) :
    (execute g T).ticks ≤ T*((2*m*n+8*m+5*n+3)*(3*cacheExponent m n T K+6)^2) := by
  let rate := (2*m*n+8*m+5*n+3)*(3*cacheExponent m n T K+6)^2
  have bound (t : ℕ) (ht : t ≤ T) : (execute g t).ticks ≤ t*rate := by
    induction t with
    | zero => simp [execute]
    | succ t ih =>
      change (execute g t).ticks + (round g (execute g t).value).ticks ≤ _
      rw [execute_value, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (round_ticks g hg (run_within g hg T t (by omega)))
  exact bound T le_rfl

/-- Replace all binary-length functions by an elementary polynomial.
This deliberately loose bound is convenient for complexity composition. -/
def polyWidth (m n T K : ℕ) :=
  (n+1)+(T+1)+(K+1)+((m+1)+(T+1)+(K+1)+1)*(T+1)

def corePolynomial (bound K : ℕ) :=
  let T := bound*K^2
  T*((2*bound*bound+8*bound+5*bound+3)*(3*polyWidth bound bound T K+6)^2)

omit [NeZero m] [NeZero n] in
theorem width_le_poly {K L T U : ℕ} (hm : m ≤ L) (hn : n ≤ L) (hT : T ≤ U) :
    cacheExponent m n T K ≤ polyWidth L L U K := by
  have size (a : ℕ) : a.size ≤ a := Nat.size_le.mpr a.lt_two_pow_self
  unfold cacheExponent polyWidth
  have sm := (size (m+1)).trans (Nat.succ_le_succ hm)
  have sn := (size (n+1)).trans (Nat.succ_le_succ hn)
  have st := (size (T+1)).trans (Nat.succ_le_succ hT)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add sn st) (size _))
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add sm st) (size _)) 1)
      (Nat.succ_le_succ hT))

theorem core_polynomial (g : Fin m → Fin n → ℤ) {K L : ℕ}
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ K) (hm : m ≤ L) (hn : n ≤ L) :
    (execute g (m*K^2)).ticks ≤ corePolynomial L K := by
  let T := m*K^2
  have hT : T ≤ L*K^2 := Nat.mul_le_mul_right _ hm
  have hw := width_le_poly (K := K) hm hn hT
  exact (execute_ticks g hg T).trans (by
    dsimp only [corePolynomial]
    gcongr)

#print axioms round_ticks
#print axioms execute_ticks
#print axioms core_polynomial

end Feedback.ApproximateRoundMeter

