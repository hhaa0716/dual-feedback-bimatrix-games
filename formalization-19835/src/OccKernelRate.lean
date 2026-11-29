import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Mean rate ratio of two branches when the second index is fixed. -/
namespace Feedback.OccKernel
open scoped BigOperators

private noncomputable abbrev r : ℝ := 1 / 64

private noncomputable def ratioAt (h : ℝ) (i j : ℕ) : ℝ :=
  min (h*r^i) (h*r^j) / max (h*r^i) (h*r^j)

private theorem ratioAt_add (h : ℝ) (hh : 0 < h) (i d : ℕ) :
    ratioAt h (i+d) i = r^d := by
  have hi : 0 < h*r^i := by positivity
  have hd : r^d ≤ 1 := pow_le_one₀ (by norm_num [r]) (by norm_num [r])
  have hw : h * r^(i+d) ≤ h * r^i := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_of_le_one_right hi.le hd
  rw [ratioAt, min_eq_left hw, max_eq_right hw, pow_add, ← mul_assoc, div_eq_iff hi.ne']
  ring

private theorem geom_le (n : ℕ) : (∑ i ∈ Finset.range n, r^i) ≤ 64/63 := by
  have he := geom_sum_mul_neg r n
  have hn : 0 ≤ r^n := by positivity
  dsimp [r] at he hn ⊢
  linarith

private theorem ratioAt_sum_le (K j : ℕ) (hj : j ≤ K) (h : ℝ) (hh : 0 < h) :
    (∑ i ∈ Finset.range K, ratioAt h i j) ≤ 65/63 := by
  have hleft : (∑ i ∈ Finset.range j, ratioAt h i j) =
      (∑ i ∈ Finset.range j, r^i) * r := by
    rw [← Finset.sum_range_reflect (fun i => ratioAt h i j) j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    obtain hi' := Finset.mem_range.mp hi
    have he : j = (j-1-i) + (i+1) := by omega
    calc
      ratioAt h (j-1-i) j = ratioAt h j (j-1-i) := by simp [ratioAt, min_comm, max_comm]
      _ = r^(i+1) := by
        conv_lhs => arg 2; rw [he]
        exact ratioAt_add h hh _ _
      _ = r^i * r := pow_succ _ _
  have hright : (∑ i ∈ Finset.range (K-j), ratioAt h (j+i) j) =
      ∑ i ∈ Finset.range (K-j), r^i := by
    apply Finset.sum_congr rfl
    intro i _
    exact ratioAt_add h hh _ _
  have he : K = j+(K-j) := by omega
  conv_lhs => arg 1; rw [he]
  rw [Finset.sum_range_add, hleft, hright]
  have h₁ := geom_le j
  have h₂ := geom_le (K-j)
  dsimp [r] at h₁ h₂ ⊢
  linarith

theorem rateRatio_uniform (K : ℕ) (h : ℝ) (hh : 0 < h) (j : Fin K) :
    (∑ i : Fin K,
      min (h*(1/64:ℝ)^(i:ℕ)) (h*(1/64:ℝ)^(j:ℕ)) /
        max (h*(1/64:ℝ)^(i:ℕ)) (h*(1/64:ℝ)^(j:ℕ))) / K ≤ 65/(63*(K:ℝ)) := by
  change (∑ i : Fin K, ratioAt h i.val j.val) / K ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i => ratioAt h i j.val)]
  calc
    _ ≤ (65/63:ℝ)/K := div_le_div_of_nonneg_right
      (ratioAt_sum_le K j.val j.isLt.le h hh) (Nat.cast_nonneg _)
    _ = _ := by rw [div_div]

end Feedback.OccKernel
