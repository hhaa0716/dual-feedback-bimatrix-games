import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! A grid rounding certificate for the discrete update in Section 2.  The
largest-remainder rule chooses a subset of the residual cardinality.  The
error estimate below holds for every such subset, including every tie choice. -/

namespace Feedback

open scoped BigOperators

noncomputable def gridFloors {m : ℕ} (D : ℕ) (x : Fin m → ℝ) (i : Fin m) : ℕ :=
  ⌊(D : ℝ) * x i⌋₊

noncomputable def gridLeft {m : ℕ} (D : ℕ) (x : Fin m → ℝ) : ℕ :=
  D - ∑ i, gridFloors D x i

noncomputable def gridCount {m : ℕ} (D : ℕ) (x : Fin m → ℝ) (J : Finset (Fin m))
    (i : Fin m) : ℕ :=
  gridFloors D x i + if i ∈ J then 1 else 0

private theorem floor_total_le {m D : ℕ} (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i = 1) : ∑ i, gridFloors D x i ≤ D := by
  have hv : ∑ i, (gridFloors D x i : ℝ) ≤ ∑ i, (D : ℝ) * x i :=
    Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx i))
  rw [← Finset.mul_sum, hs, mul_one] at hv
  exact_mod_cast hv

theorem gridLeft_le_dimension {m D : ℕ} (x : Fin m → ℝ) (hs : ∑ i, x i = 1) :
    gridLeft D x ≤ m := by
  have hv : ∑ i, (D : ℝ) * x i ≤ ∑ i, ((gridFloors D x i : ℝ) + 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_of_lt (Nat.lt_floor_add_one ((D : ℝ) * x i))
  rw [← Finset.mul_sum, hs, mul_one, Finset.sum_add_distrib] at hv
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hv
  have hn : D ≤ (∑ i, gridFloors D x i) + m := by exact_mod_cast hv
  unfold gridLeft
  omega

theorem gridCount_spec {m D : ℕ} (x : Fin m → ℝ) (hD : 0 < D)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (J : Finset (Fin m))
    (hJ : J.card = gridLeft D x) :
    (∑ i, gridCount D x J i) = D ∧
    (∑ i, (gridCount D x J i : ℝ) / D) = 1 ∧
    ∀ i, |(gridCount D x J i : ℝ) / D - x i| ≤ 1 / (D : ℝ) := by
  have hsum : ∑ i, gridCount D x J i = D := by
    simp only [gridCount, Finset.sum_add_distrib]
    have hones : ∑ i : Fin m, (if i ∈ J then (1 : ℕ) else 0) = J.card := by simp
    rw [hones, hJ, gridLeft]
    have := floor_total_le (D := D) x hx hs
    omega
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨hsum, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have hmass : (∑ i, (gridCount D x J i : ℝ)) = D := by exact_mod_cast hsum
    rw [hmass, div_self (ne_of_gt hd)]
  · intro i
    have hfloor : (gridFloors D x i : ℝ) ≤ (D : ℝ) * x i :=
      Nat.floor_le (mul_nonneg (le_of_lt hd) (hx i))
    have hceil : (D : ℝ) * x i < (gridFloors D x i : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [div_sub' (ne_of_gt hd), abs_div, abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ (le_of_lt hd)
    by_cases hi : i ∈ J
    · simp only [gridCount, if_pos hi, Nat.cast_add, Nat.cast_one]
      rw [abs_le]
      constructor <;> linarith
    · simp only [gridCount, if_neg hi, add_zero]
      rw [abs_le]
      constructor <;> linarith

/-- There is always a legal selection of the needed increments.  The previous
theorem also applies to the algorithm's specified largest-remainder selection. -/
theorem exists_grid_counts {m D : ℕ} (x : Fin m → ℝ) (hD : 0 < D)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    ∃ J : Finset (Fin m), J.card = gridLeft D x ∧
      (∑ i, gridCount D x J i) = D ∧
      (∑ i, (gridCount D x J i : ℝ) / D) = 1 ∧
      ∀ i, |(gridCount D x J i : ℝ) / D - x i| ≤ 1 / (D : ℝ) := by
  have hleft : gridLeft D x ≤ (Finset.univ : Finset (Fin m)).card := by
    simpa using gridLeft_le_dimension (D := D) x hs
  obtain ⟨J, _, hJ⟩ := Finset.exists_subset_card_eq hleft
  exact ⟨J, hJ, gridCount_spec x hD hx hs J hJ⟩

/-- Descending full fractional remainder, then ascending input index for a tie. -/
noncomputable def rankedGridIndices {m : ℕ} (D : ℕ) (x : Fin m → ℝ) : List (Fin m) :=
  let rem (i : Fin m) := (D : ℝ) * x i - gridFloors D x i
  (List.finRange m).mergeSort
    (fun i j => decide (rem j < rem i ∨ rem j = rem i ∧ i.val ≤ j.val))

noncomputable def roundedGridIndices {m : ℕ} (D : ℕ) (x : Fin m → ℝ) : Finset (Fin m) :=
  ((rankedGridIndices D x).take (gridLeft D x)).toFinset

theorem roundedGridIndices_card {m D : ℕ} (x : Fin m → ℝ) (hs : ∑ i, x i = 1) :
    (roundedGridIndices D x).card = gridLeft D x := by
  have perm : (rankedGridIndices D x).Perm (List.finRange m) :=
    List.mergeSort_perm _ _
  have nodup : (rankedGridIndices D x).Nodup := perm.nodup_iff.mpr (List.nodup_finRange m)
  have hlen : (rankedGridIndices D x).length = m := by
    simpa using perm.length_eq
  unfold roundedGridIndices
  rw [List.toFinset_card_of_nodup (nodup.sublist (List.take_sublist ..)),
    List.length_take, hlen, min_eq_left (gridLeft_le_dimension x hs)]

/-- The sum preservation, positivity and coordinate error for the exact
largest-remainder rule in the paper, including its tie-breaking convention. -/
theorem largestRemainder_spec {m D : ℕ} (x : Fin m → ℝ) (hD : 0 < D)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    let count := gridCount D x (roundedGridIndices D x)
    (∑ i, count i) = D ∧ (∑ i, (count i : ℝ) / D) = 1 ∧
      (∀ i, 0 ≤ (count i : ℝ) / D) ∧
      ∀ i, |(count i : ℝ) / D - x i| ≤ 1 / (D : ℝ) := by
  dsimp only
  obtain ⟨hcount, hmass, hdiff⟩ := gridCount_spec x hD hx hs _
    (roundedGridIndices_card x hs)
  exact ⟨hcount, hmass, fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hdiff⟩

end Feedback
