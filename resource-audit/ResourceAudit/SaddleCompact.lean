import Feedback.Minimax
import Mathlib.Topology.Order.Compact

/-! The exact primal and dual strategies and their common value form one
nonempty compact polyhedron for every nonempty finite matrix game. -/
open scoped BigOperators
open Set

namespace Feedback.BasicSaddle

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Joint primal and dual feasibility, using one shared value coordinate. -/
def Feasible (M : ι → κ → ℝ) (z : (ι ⊕ κ ⊕ Unit) → ℝ) : Prop :=
  (fun i => z (.inl i)) ∈ stdSimplex ℝ ι ∧
  (fun j => z (.inr (.inl j))) ∈ stdSimplex ℝ κ ∧
  (∀ i, (∑ j, M i j * z (.inr (.inl j))) ≤ z (.inr (.inr ()))) ∧
  ∀ j, z (.inr (.inr ())) ≤ ∑ i, z (.inl i) * M i j

theorem feasible_nonempty [Nonempty ι] [Nonempty κ] (M : ι → κ → ℝ) :
    {z | Feasible M z}.Nonempty := by
  obtain ⟨x, hx, y, hy, v, hr, hc⟩ := Minimax.exists_saddle M
  exact ⟨Sum.elim x (Sum.elim y (fun _ => v)), hx, hy, hr, hc⟩

theorem feasible_isClosed (M : ι → κ → ℝ) : IsClosed {z | Feasible M z} := by
  simp only [Feasible, ofPred_and, ofPred_forall]
  refine IsClosed.inter ((isClosed_stdSimplex ℝ ι).preimage ?_)
    (IsClosed.inter ((isClosed_stdSimplex ℝ κ).preimage ?_)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_le ?_ ?_)
        (isClosed_iInter fun j => isClosed_le ?_ ?_))) <;> fun_prop

theorem feasible_isCompact [Nonempty ι] [Nonempty κ] (M : ι → κ → ℝ) :
    IsCompact {z | Feasible M z} := by
  classical
  let i₀ := Classical.arbitrary ι
  let j₀ := Classical.arbitrary κ
  obtain ⟨L, hL⟩ := (finite_range (M i₀)).bddBelow
  obtain ⟨U, hU⟩ := (finite_range (fun i => M i j₀)).bddAbove
  refine (isCompact_Icc (a := fun _ : ι ⊕ κ ⊕ Unit => min L 0)
    (b := fun _ => max U 1)).of_isClosed_subset (feasible_isClosed M) ?_
  intro z hz
  obtain ⟨hx, hy, hr, hc⟩ := hz
  have lo : L ≤ z (.inr (.inr ())) := by
    calc
      L = ∑ j, L * z (.inr (.inl j)) := by rw [← Finset.mul_sum, hy.2, mul_one]
      _ ≤ ∑ j, M i₀ j * z (.inr (.inl j)) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hL ⟨j,rfl⟩) (hy.1 j))
      _ ≤ _ := hr i₀
  have hi : z (.inr (.inr ())) ≤ U := by
    calc
      _ ≤ ∑ i, z (.inl i) * M i j₀ := hc j₀
      _ ≤ ∑ i, z (.inl i) * U :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hU ⟨i,rfl⟩) (hx.1 i))
      _ = U := by rw [← Finset.sum_mul, hx.2, one_mul]
  constructor
  · rintro (i | j | ⟨⟩)
    · exact (min_le_right _ _).trans (hx.1 i)
    · exact (min_le_right _ _).trans (hy.1 j)
    · exact (min_le_left _ _).trans lo
  · rintro (i | j | ⟨⟩)
    · exact (mem_Icc_of_mem_stdSimplex hx i).2.trans (le_max_right _ _)
    · exact (mem_Icc_of_mem_stdSimplex hy j).2.trans (le_max_right _ _)
    · exact hi.trans (le_max_left _ _)

end Feedback.BasicSaddle
