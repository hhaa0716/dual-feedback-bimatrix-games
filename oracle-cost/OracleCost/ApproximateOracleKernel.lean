import OracleCost.ApproximateCoreCost
import Feedback.ApproximateCachedSolve

/-! Costed preprocessing and the cached loop, including the three natural
multiplications that compute the resolution and the finite clock. The
reported cost is the charge of the same calls supplying the output state. -/
namespace Feedback.ApproximateOracleKernel
open ApproximatePrimitives ApproximateMeter ApproximateLP ApproximateCache ApproximateRoundMeter
variable {m n : ℕ} [NeZero m] [NeZero n]

def natMul (a b : ℕ) : Charged ℕ := ⟨a*b,cost .mul a b⟩

theorem natMul_value (a b : ℕ) : ((natMul a b).value : ℤ) = eval .mul a b := by
  exact Nat.cast_mul a b

def clock (m N : ℕ) : Charged (ℕ × ℕ) :=
  let k := natMul 6 N
  let kk := natMul k.value k.value
  let t := natMul m kk.value
  ⟨(k.value,t.value), k.ticks+kk.ticks+t.ticks⟩

theorem clock_value (m N : ℕ) : (clock m N).value = (6*N,m*(6*N)^2) := by
  simp only [clock,natMul,sq]

theorem clock_ticks (m N L k : ℕ) (hm : m ≤ L) (hk : 6*N ≤ 2^k) :
    (clock m N).ticks ≤ 3*(L+2*k+6)^2 := by
  let W := L+2*k+4
  have wmono {a : ℕ} (h : a ≤ W) : (2:ℕ)^a ≤ 2^W := Nat.pow_le_pow_right (by decide) h
  have hc : 6 ≤ (2:ℕ)^W := (show 6 ≤ (2:ℕ)^3 by decide).trans (wmono (by dsimp [W]; omega))
  have hK := hk.trans (wmono (by dsimp [W]; omega))
  have hN : N ≤ (2:ℕ)^W := (by omega : N ≤ 6*N).trans hK
  have hM := hm.trans (L.lt_two_pow_self.le.trans (wmono (by dsimp [W]; omega)))
  have hKK : (6*N)*(6*N) ≤ (2:ℕ)^W := by
    calc
      _ ≤ (2:ℕ)^k * 2^k := Nat.mul_le_mul hk hk
      _ = (2:ℕ)^(k+k) := (pow_add ..).symm
      _ ≤ _ := wmono (by dsimp [W]; omega)
  have charge (a b : ℕ) (ha : a ≤ 2^W) (hb : b ≤ 2^W) :
      cost .mul a b ≤ (L+2*k+6)^2 := costBound .mul a b W ha hb
  have h₁ := charge 6 N hc hN
  have h₂ := charge (6*N) (6*N) hK hK
  have h₃ := charge m ((6*N)*(6*N)) hM hKK
  exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans_eq (by ring)

def launch (A : Fin m → Fin n → ℚ) (N : ℕ) : Charged (Cache m n × ℕ) :=
  let p := clock m N
  let table := ApproximateDigitCost.compile A p.value.1
  let result := execute (ApproximateDigitCost.read table) p.value.2
  ⟨(result.value,p.value.2),p.ticks+ApproximateDigitCost.bitCost table+result.ticks⟩

def run (A : Fin m → Fin n → ℚ) (N : ℕ) : Charged (Cache m n) :=
  let r := launch A N
  ⟨r.value.1,r.ticks⟩

omit [NeZero m] in
theorem launch_clock (A : Fin m → Fin n → ℚ) (N : ℕ) :
    (launch A N).value.2 = m*(6*N)^2 := by
  simp only [launch,clock_value]

omit [NeZero m] in
theorem run_value (A : Fin m → Fin n → ℚ) (N : ℕ) :
    (run A N).value = finalCache A N := by
  simp only [run,launch,clock_value,finalCache]

/-- Polynomial in encoding length and dimensions when precision is fixed.
Here b bounds the actual input coefficient bits and K=6N is the fixed
precision parameter. -/
def budget (L b k K : ℕ) : ℕ :=
  3*(L+2*k+6)^2 + 4*L*L*(b+k+3)^2 + corePolynomial L K

theorem run_ticks (A : Fin m → Fin n → ℚ) (N L b k : ℕ)
    (ha : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1)
    (hb : ∀ i j, |(A i j).num| ≤ (2:ℤ)^b ∧ (A i j).den ≤ 2^b)
    (hk : 6*N ≤ 2^k) (hm : m ≤ L) (hn : n ≤ L) :
    (run A N).ticks ≤ budget L b k (6*N) := by
  dsimp only [run, launch, budget]
  rw [clock_value]
  have hd := ApproximateDigitCost.preprocess_cost A (6*N) b k hb hk
  have hD : 4*m*n*(b+k+3)^2 ≤ 4*L*L*(b+k+3)^2 := by gcongr
  exact Nat.add_le_add (Nat.add_le_add (clock_ticks m N L k hm hk) (hd.trans hD))
    (core_polynomial _ (ApproximateDigitCost.read_range A (6*N) ha) hm hn)

#print axioms run_value
#print axioms run_ticks

end Feedback.ApproximateOracleKernel

