import OccKernel
import OccDensityWeights

/-! Finite-rank domination for the maximum of independent uniform ranks.

For a nonnegative payoff, the final maximum either equals the initial rank
or one of the larger ranks sampled in the subsequent independent draws.
The sum over those draws is a union bound that preserves the mass of the
outer rank distribution strictly below each payoff coordinate. -/

namespace Feedback.OccKernel
open scoped BigOperators
noncomputable section

private def above {K : ℕ} (f : Fin K → ℝ) (i : Fin K) : ℝ :=
  meanRank (fun j => if i < j then f j else 0)

private theorem above_antitone {K : ℕ} (f : Fin K → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Antitone (above f) := by
  intro i j hij
  apply meanRank_mono
  intro t
  by_cases hj : j < t
  · simp only [if_pos hj, if_pos (hij.trans_lt hj), le_refl]
  · rw [if_neg hj]
    split_ifs
    · exact hf t
    · exact le_rfl

private theorem maxTransition_once {K : ℕ} [NeZero K] (f : Fin K → ℝ)
    (hf : ∀ i, 0 ≤ f i) (i : Fin K) :
    maxTransition f i ≤ f i + above f i := by
  unfold maxTransition
  calc
    _ ≤ meanRank (fun j => f i + (if i < j then f j else 0)) := by
      apply meanRank_mono
      intro j
      by_cases h : i < j
      · simp only [max_eq_right h.le, if_pos h]
        linarith [hf i]
      · simp [if_neg h, max_eq_left (le_of_not_gt h)]
    _ = _ := by rw [meanRank_add, meanRank_const]; rfl

private theorem rank_iterate_bound {K : ℕ} [NeZero K] (f : Fin K → ℝ)
    (hf : ∀ i, 0 ≤ f i) (k : ℕ) (i : Fin K) :
    (maxTransition^[k] f) i ≤ f i + (k:ℝ) * above f i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ meanRank (fun j => f (max i j) + (k:ℝ) * above f i) := by
        apply meanRank_mono
        intro j
        exact (ih (max i j)).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (above_antitone f hf (le_max_left i j))
            (Nat.cast_nonneg k)))
      _ = maxTransition f i + (k:ℝ) * above f i := by
        rw [meanRank_add, meanRank_const]; rfl
      _ ≤ _ := by
        rw [Nat.cast_succ]
        linarith [maxTransition_once f hf i]

private theorem weighted_above_le {K : ℕ} [NeZero K]
    (μ f : Fin K → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hμ : ∀ j, ∑ i ∈ Finset.Iio j, μ i ≤ (K:ℝ) * μ j / 6) :
    ∑ i, μ i * above f i ≤ (∑ i, μ i * f i) / 6 := by
  classical
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  calc
    _ = (∑ i, ∑ j, (if i < j then μ i else 0) * f j)/(K:ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      unfold above meanRank
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = (∑ j, (∑ i ∈ Finset.Iio j, μ i) * f j)/(K:ℝ) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      congr 1
      have hh : Finset.Iio j = Finset.univ.filter (fun i : Fin K => i < j) := by
        ext x
        simp
      rw [hh, Finset.sum_filter]
    _ ≤ (∑ j, ((K:ℝ)*μ j/6) * f j)/(K:ℝ) := by
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hμ j) (hf j)) hK.le
    _ = _ := by
      rw [Finset.sum_div, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      field_simp

theorem tail_maxTransition_le (c : Clock) (f : Fin c.K → ℝ)
    (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    ∑ i, Occ35.tailMass c i * (maxTransition^[k] f) i ≤
      (1+(k:ℝ)/6) * ∑ i, Occ35.tailMass c i * f i := by
  let _ : NeZero c.K := ⟨c.K_pos.ne'⟩
  have ha := weighted_above_le (Occ35.tailMass c) f hf (Occ35.tailMass_Iio_le c)
  calc
    _ ≤ ∑ i, Occ35.tailMass c i * (f i+(k:ℝ)*above f i) := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (rank_iterate_bound f hf k i) (Occ35.tailMass_nonneg c i)
    _ = (∑ i, Occ35.tailMass c i * f i) + (k:ℝ)*∑ i, Occ35.tailMass c i * above f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k)
      linarith

end
end Feedback.OccKernel
