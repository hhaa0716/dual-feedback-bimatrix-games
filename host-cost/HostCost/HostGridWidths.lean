import HostCost.HostGridCost

/-! Width of the stored data for the pairwise implementation. The left-over
count can be negative on unnormalized test data, so it is measured with its
sign. Valid mixed rows have the stronger output invariant in HostGridBridge. -/
namespace Feedback.HostGridCost
open ApproximatePrimitives
open scoped BigOperators

theorem branch_widths {m : ℕ} (D Q P w : ℕ) (u v : Vector ℕ m) (B : ℕ)
    (hD : 0 < D) (hQ : 0 < Q) (hP : 0 < P) (hw : w ≤ P)
    (hu : ∀ i : Fin m, u[i] ≤ D) (hv : ∀ i : Fin m, v[i] ≤ Q)
    (hcap : P*D*Q ≤ 2^B) (hmD : m*D ≤ 2^B) :
    let table := (collect (fun j : Fin m => HostGridCells.cell D Q P w u[j] v[j])).value
    let r := table.map (fun e => e.2.2)
    let total := ∑ j : Fin m, table[j].2.1
    bits ((D:ℤ)-total) ≤ B+2 ∧ ∀ i : Fin m,
      bits table[i].1 ≤ B+2 ∧ bits table[i].2.1 ≤ B+2 ∧ bits table[i].2.2 ≤ B+2 ∧
      bits (HostGridRanks.rank r i).value ≤ B+2 := by
  intro table r total
  have hm := (Nat.le_mul_of_pos_right m hD).trans hmD
  have hd : D ≤ 2^B := ((Nat.le_mul_of_pos_left D hP).trans
    (Nat.le_mul_of_pos_right (P*D) hQ)).trans hcap
  have entries (i : Fin m) : table[i].1 ≤ 2^B ∧ table[i].2.1 ≤ D ∧ table[i].2.2 ≤ 2^B := by
    dsimp only [table]
    rw [collect_value,HostGridCells.cell_value]
    let n := GridTransitionEncoding.stepNumer D Q P w u[i] v[i]
    have hn : n ≤ P*D*Q := GridTransitionEncoding.stepNumer_le hw (hu i) (hv i)
    have hf : n/(P*Q) ≤ D := calc
      _ ≤ (D*(P*Q))/(P*Q) := Nat.div_le_div_right (by
        simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hn)
      _ = _ := Nat.mul_div_cancel _ (Nat.mul_pos hP hQ)
    exact ⟨hn.trans hcap,hf,(Nat.mod_le ..).trans (hn.trans hcap)⟩
  have ht : total ≤ 2^B := calc
    _ ≤ ∑ _j : Fin m, D := Finset.sum_le_sum fun j _ => (entries j).2.1
    _ = m*D := by simp
    _ ≤ _ := hmD
  have intWidth (z : ℤ) (hz : |z| ≤ (2:ℤ)^B) : bits z ≤ B+2 := by
    apply bitsBound
    rw [← Int.natCast_natAbs] at hz
    exact_mod_cast hz
  constructor
  · apply intWidth
    have h₁ : (D:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hd
    have h₂ : (total:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast ht
    exact abs_le.mpr ⟨by omega,by omega⟩
  · intro i
    have hj := entries i
    have h := HostGridRanks.rank_bounds r i
    exact ⟨bitsBound _ _ hj.1, bitsBound _ _ (hj.2.1.trans hd), bitsBound _ _ hj.2.2,
      intWidth _ (by rw [abs_of_nonneg h.1]; exact h.2.trans (by exact_mod_cast hm))⟩

end Feedback.HostGridCost
