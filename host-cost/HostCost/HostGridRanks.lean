import Feedback.ApproximateMeterSum

/-! A charged pass comparing one target against all cached integer
remainders. The strict index comparison affects only equal remainders. -/
namespace Feedback.HostGridRanks
open ApproximateMeter ApproximatePrimitives
open scoped BigOperators

def flag (ri rj i j : ℕ) : Charged ℤ :=
  let gt := op .lt ri rj
  let eq := op .eq ri rj
  let earlier := op .lt j i
  let tie := op .mul eq.value earlier.value
  let any := op .add gt.value tie.value
  ⟨any.value, gt.ticks+eq.ticks+earlier.ticks+tie.ticks+any.ticks⟩

theorem flag_value (ri rj i j : ℕ) :
    (flag ri rj i j).value = (if ri < rj ∨ ri = rj ∧ j < i then 1 else 0) := by
  simp only [flag, op_value, eval, Int.ofNat_lt, Int.ofNat_inj]
  split_ifs <;> omega

theorem flag_ticks (ri rj i j B : ℕ)
    (hi : i ≤ 2^B) (hj : j ≤ 2^B) (hri : ri ≤ 2^B) (hrj : rj ≤ 2^B) :
    (flag ri rj i j).ticks ≤ 5*(B+2)^2 := by
  let cap := (B+2)^2
  have h1 : 1 ≤ 2^B := Nat.one_le_two_pow
  have cmp (p : Prop) [Decidable p] : (if p then (1:ℤ) else 0).natAbs ≤ 2^B := by
    split_ifs <;> simp [h1]
  have hmul : (eval .mul (eval .eq (ri:ℤ) rj) (eval .lt (j:ℤ) i)).natAbs ≤ 2^B := by
    simp only [eval]
    split_ifs <;> simp [h1]
  have h0 : cost .lt (ri:ℤ) rj ≤ cap := costBound _ _ _ B hri hrj
  have he : cost .eq (ri:ℤ) rj ≤ cap := costBound _ _ _ B hri hrj
  have hl : cost .lt (j:ℤ) i ≤ cap := costBound _ _ _ B hj hi
  have hp : cost .mul (eval .eq (ri:ℤ) rj) (eval .lt (j:ℤ) i) ≤ cap :=
    costBound _ _ _ B (cmp _) (cmp _)
  have ha : cost .add (eval .lt (ri:ℤ) rj) (eval .mul (eval .eq (ri:ℤ) rj)
      (eval .lt (j:ℤ) i)) ≤ cap := costBound _ _ _ B (cmp _) hmul
  simp only [flag, op_ticks, op_value]
  omega

def rank {m : ℕ} (r : Vector ℕ m) (i : Fin m) : Charged ℤ :=
  let v := vector (fun j : Fin m => flag r[i] r[j] i.val j.val)
  let total := sum v.value
  ⟨total.value,v.ticks+total.ticks⟩

theorem rank_value {m : ℕ} (r : Vector ℕ m) (i : Fin m) :
    (rank r i).value = ∑ j : Fin m, if r[i] < r[j] ∨ r[i] = r[j] ∧ j.val < i.val then 1 else 0 := by
  simp only [rank,sum_value]
  apply Finset.sum_congr rfl
  intro j _
  exact (vector_value _ j).trans (flag_value ..)

theorem rank_bounds {m : ℕ} (r : Vector ℕ m) (i : Fin m) : 0 ≤ (rank r i).value ∧
    (rank r i).value ≤ m := by
  rw [rank_value]
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split_ifs <;> norm_num
  · calc
      _ ≤ ∑ _j : Fin m, (1:ℤ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp

theorem rank_ticks {m : ℕ} (r : Vector ℕ m) (i : Fin m) (B : ℕ)
    (hm : m ≤ 2^B) (hr : ∀ j : Fin m, r[j] ≤ 2^B) :
    (rank r i).ticks ≤ 6*m*(B+2)^2 := by
  let v := vector (fun j : Fin m => flag r[i] r[j] i.val j.val)
  have hflag := vector_ticks_le (fun j : Fin m => flag r[i] r[j] i.val j.val) (5*(B+2)^2)
    (fun j => flag_ticks _ _ _ _ B (i.isLt.le.trans hm) (j.isLt.le.trans hm) (hr i) (hr j))
  have hm' : (m:ℤ) ≤ (2:ℤ)^B := by exact_mod_cast hm
  have hsum : (sum v.value).ticks ≤ m*(B+2)^2 := by
    apply sum_ticks _ B
    · intro j
      simp only [v,vector_value,flag_value]
      split_ifs <;> norm_num
    · rw [← sum_value]
      exact (rank_bounds r i).2.trans hm'
  exact (Nat.add_le_add hflag hsum).trans_eq (by ring)

end Feedback.HostGridRanks
