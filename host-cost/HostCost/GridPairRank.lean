import ResourceAudit.GridIntegerSorting

/-! The index tie break makes the descending remainder order strict between
distinct coordinates. A coordinate's position is therefore the number of
strict predecessors; it can be computed by comparing it with every index. -/
namespace Feedback.GridPairRank

variable {m : ℕ}

def before (r : Fin m → ℕ) (j i : Fin m) : Prop :=
  r i < r j ∨ r i = r j ∧ j.val < i.val

instance (r : Fin m → ℕ) (j i : Fin m) : Decidable (before r j i) := by
  unfold before
  infer_instance

def pos (r : Fin m → ℕ) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j => before r j i)).card

theorem pos_eq_sum (r : Fin m → ℕ) (i : Fin m) :
    pos r i = ∑ j, if before r j i then 1 else 0 := by
  simp [pos]

private abbrev prior (r : Fin m → ℕ) (j i : Fin m) : Prop :=
  r i < r j ∨ r i = r j ∧ j.val ≤ i.val

private theorem count_before_take (r : Fin m → ℕ) (i : Fin m) (l : List (Fin m))
    (hs : l.Pairwise (prior r)) (hi : i ∈ l) (n : ℕ) :
    i ∈ l.take n ↔ l.countP (fun j => decide (before r j i)) < n := by
  induction l generalizing n with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
    cases n with
    | zero => simp
    | succ n =>
      by_cases h : x = i
      · subst x
        have hz : xs.countP (fun j => decide (before r j i)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro j hj
          have hh := hx j hj
          simp only [decide_eq_true_eq]
          unfold before prior at *
          omega
        have hn : ¬before r i i := by simp [before]
        rw [List.countP_cons, hz]
        simp [hn]
      · have hix : i ≠ x := Ne.symm h
        have his : i ∈ xs := (List.mem_cons.mp hi).resolve_left hix
        have hh := hx i his
        have hne : x.val ≠ i.val := fun he => h (Fin.ext he)
        have hstrict : before r x i := by unfold before prior at *; omega
        simpa [List.countP_cons, hix, hstrict] using ih ht his n

theorem mem_take_iff (L : ℕ) (a : Fin m → ℕ) (k : ℕ) (i : Fin m) :
    i ∈ ((GridIntegerSorting.ranked L a).take k).toFinset ↔
      pos (fun j => a j % L) i < k := by
  let r := fun j => a j % L
  let cmp (j i : Fin m) := decide (prior r j i)
  let l := (List.finRange m).mergeSort cmp
  have hsorted : l.Pairwise (prior r) := by
    have tr : ∀ x y z, cmp x y → cmp y z → cmp x z := by
      simp only [cmp, decide_eq_true_eq, prior]
      intros
      omega
    have tot : ∀ x y, cmp x y || cmp y x := by
      simp only [cmp, Bool.or_eq_true, decide_eq_true_eq, prior]
      intros
      omega
    simpa only [l, cmp, decide_eq_true_eq] using List.pairwise_mergeSort tr tot (List.finRange m)
  have allmem (x : Fin m) : x ∈ l := List.mem_mergeSort.mpr (List.mem_finRange x)
  have nd : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange m)
  have hall : l.toFinset = Finset.univ := by
    ext x
    simp [allmem]
  change i ∈ (l.take k).toFinset ↔ pos r i < k
  rw [List.mem_toFinset, count_before_take r i l hsorted (allmem i), pos, ← hall,
    nd.card_eq_countP]

theorem mem_selected_iff (D L : ℕ) (a : Fin m → ℕ) (i : Fin m) :
    i ∈ GridIntegerSorting.selected D L a ↔ pos (fun j => a j % L) i < D - ∑ j, a j / L :=
  mem_take_iff L a _ i

end Feedback.GridPairRank
