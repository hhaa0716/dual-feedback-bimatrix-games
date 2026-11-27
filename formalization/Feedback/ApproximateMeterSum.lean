import Feedback.ApproximateMeterBasic

/-! A single pass over a materialized vector. The state contains both the
running signed-integer total and the actual charges incurred by its additions. -/
namespace Feedback.ApproximateMeter
open scoped BigOperators

private def sumFrom {n : ℕ} (v : Vector ℤ n) : (k : ℕ) → k ≤ n → Charged ℤ → Charged ℤ
  | 0, _, c => c
  | k+1, hk, c =>
    let j : Fin n := ⟨k, hk⟩
    let z := op .add c.value v[j]
    sumFrom v k (by omega) ⟨z.value, c.ticks+z.ticks⟩

def sum {n : ℕ} (v : Vector ℤ n) : Charged ℤ := sumFrom v n le_rfl ⟨0,0⟩

private def prefixTotal {n : ℕ} (v : Vector ℤ n) (k : ℕ) (hk : k ≤ n) : ℤ :=
  ∑ i : Fin k, v[(⟨i.val,i.isLt.trans_le hk⟩ : Fin n)]

private theorem prefix_succ {n : ℕ} (v : Vector ℤ n) (k : ℕ) (hk : k+1 ≤ n) :
    prefixTotal v (k+1) hk = prefixTotal v k (by omega) + v[(⟨k,hk⟩ : Fin n)] := by
  unfold prefixTotal
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem sumFrom_value {n : ℕ} (v : Vector ℤ n) (k : ℕ) (hk : k ≤ n) (c : Charged ℤ) :
    (sumFrom v k hk c).value = c.value + prefixTotal v k hk := by
  induction k generalizing c with
  | zero => simp [sumFrom, prefixTotal]
  | succ k ih =>
    rw [sumFrom, ih, prefix_succ]
    change (c.value+_) + _ = _
    omega

theorem sum_value {n : ℕ} (v : Vector ℤ n) : (sum v).value = ∑ i : Fin n, v[i] := by
  rw [sum, sumFrom_value, zero_add]
  rfl

private theorem sumFrom_ticks {n : ℕ} (v : Vector ℤ n) (B : ℕ) (hnn : ∀ i : Fin n, 0 ≤ v[i])
    (k : ℕ) (hk : k ≤ n) (c : Charged ℤ) (hc : 0 ≤ c.value)
    (hbound : c.value + prefixTotal v k hk ≤ (2:ℤ)^B) :
    (sumFrom v k hk c).ticks ≤ c.ticks + k*(B+2)^2 := by
  induction k generalizing c with
  | zero => simp [sumFrom]
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    have hk' : k ≤ n := by omega
    have hrest : 0 ≤ prefixTotal v k hk' := Finset.sum_nonneg (fun i _ => hnn _)
    rw [prefix_succ] at hbound
    change c.value + (prefixTotal v k hk' + v[j]) ≤ _ at hbound
    have hj := hnn j
    have hcost := ApproximatePrimitives.costBound_of_abs .add c.value v[j] B
      (by rw [abs_of_nonneg hc]; omega) (by rw [abs_of_nonneg hj]; omega)
    let c' : Charged ℤ := ⟨(op .add c.value v[j]).value, c.ticks+(op .add c.value v[j]).ticks⟩
    have hv : c'.value = c.value+v[j] := rfl
    have ht : c'.ticks = c.ticks+ApproximatePrimitives.cost .add c.value v[j] := rfl
    have h := ih hk' c' (by rw [hv]; omega) (by rw [hv]; omega)
    change (sumFrom v k hk' c').ticks ≤ _
    rw [ht] at h
    rw [Nat.succ_mul]
    omega

theorem sum_ticks {n : ℕ} (v : Vector ℤ n) (B : ℕ) (hnn : ∀ i : Fin n, 0 ≤ v[i])
    (htotal : (∑ i : Fin n, v[i]) ≤ (2:ℤ)^B) :
    (sum v).ticks ≤ n*(B+2)^2 := by
  have h := sumFrom_ticks v B hnn n le_rfl ⟨0,0⟩ le_rfl (by
    change 0 + (∑ i : Fin n, v[i]) ≤ _
    rwa [zero_add])
  simpa [sum] using h

end Feedback.ApproximateMeter
