import OccKernel

/-! Inner occupancy moment, applied directly to the repeated maximum-rank transition. -/

namespace Feedback.Occ35

open Feedback.OccKernel
open scoped BigOperators

private theorem mean_smul {K : ℕ} (d : Fin K → ℝ) (a : ℝ) :
    meanRank (fun j => a*d j) = a * meanRank d := by
  simp [meanRank, ← Finset.mul_sum, mul_div_assoc]

/-- A newly drawn index can contribute its entire deficit only on the
remaining part of the unit budget. This pointwise product bound works even
when the deficits themselves are unrelated to rank order. -/
theorem maxTransition_deficit {K : ℕ} [NeZero K] (d : Fin K → ℝ)
    (hd : ∀ j, d j ∈ Set.Icc 0 1) (k : ℕ) (i : Fin K) :
    maxTransition^[k] d i ≤ 1 - (1-d i)*(1-meanRank d)^k := by
  have hm : meanRank d ≤ 1 :=
    (meanRank_mono fun j => (hd j).2).trans (meanRank_const (K:=K) 1).le
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' (f:=maxTransition)]
    change meanRank (fun j => maxTransition^[k] d (max i j)) ≤ _
    let a := (1-meanRank d)^k
    have ha : 0 ≤ a := pow_nonneg (sub_nonneg.mpr hm) _
    have hstep (j : Fin K) :
        maxTransition^[k] d (max i j) ≤ 1-((1-d i)*a)*(1-d j) := by
      apply (ih _).trans
      have hp : (1-d i)*(1-d j) ≤ 1-d (max i j) := by
        rcases le_total i j with h | h
        · rw [max_eq_right h]
          nlinarith [mul_nonneg (hd i).1 (sub_nonneg.mpr (hd j).2)]
        · rw [max_eq_left h]
          nlinarith [mul_nonneg (hd j).1 (sub_nonneg.mpr (hd i).2)]
      dsimp [a] at *
      linarith only [mul_le_mul_of_nonneg_right hp ha]
    apply (meanRank_mono hstep).trans
    rw [← meanRank_sub, meanRank_const, mean_smul, ← meanRank_sub, meanRank_const]
    dsimp [a]
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- The mean deficit at the greatest of a positive number of uniform ranks. -/
theorem mean_maxTransition_deficit {K : ℕ} [NeZero K] (d : Fin K → ℝ)
    (hd : ∀ j, d j ∈ Set.Icc 0 1) (k : ℕ) :
    meanRank (maxTransition^[k] d) ≤ 1-(1-meanRank d)^(k+1) := by
  apply (meanRank_mono (maxTransition_deficit d hd k)).trans
  rw [← meanRank_sub, meanRank_const]
  have hr : (fun (j : Fin K) => (1-d j)*(1-meanRank d)^k) =
      fun j => (1-meanRank d)^k*(1-d j) := by funext j; ring
  rw [hr, mean_smul, ← meanRank_sub, meanRank_const, pow_succ]

/-- Every tangent used by the anchored estimate has slope at least one
throughout this range of centers. The initial and final degrees are included. -/
theorem deficit_tangent_slope_ge_one {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 33)
    {z : ℝ} (hz : z ≤ 1/12) :
    1 ≤ (n : ℝ)*(1-z)^(n-1) := by
  have hbase : (11/12:ℝ) ≤ 1-z := by linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/12) hbase (n-1)
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))
  interval_cases n <;> norm_num

end Feedback.Occ35
