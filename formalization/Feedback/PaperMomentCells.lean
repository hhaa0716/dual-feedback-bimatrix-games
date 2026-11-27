import Feedback.PaperMoments
import Feedback.ScaleIntegrals
import Feedback.PotentialBuffer

/-! The gate-weighted moment splits exactly at the head/tail grid node. -/
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback
noncomputable section
/-- Reindex the head without changing the values assigned to its scales. -/
theorem sum_head_fin (c : Clock) (B : Fin c.K → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin c.K => k.val < 2*c.K/3), B k) =
      ∑ i : Fin (2*c.K/3), B ⟨i.val, by have := i.isLt; omega⟩ := by
  apply Finset.sum_bij (fun k hk => (⟨k.val,(Finset.mem_filter.mp hk).2⟩ : Fin (2*c.K/3)))
  · intro k hk
    exact Finset.mem_univ _
  · intro k hk j hj h
    exact Fin.ext (congrArg (fun x : Fin (2*c.K/3) => x.val) h)
  · intro i _
    exact ⟨⟨i.val, by have := i.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩,rfl⟩
  · intro k hk
    rfl

theorem gate_test_split (c : Clock) (buf : ℝ → ℝ) (t : ℝ) (B : Fin c.K → ℝ) :
    (∑ k, paperGate c buf k t * B k)/c.K =
      (3/4)*paperGateFactor (buf t) *
        ((∑ k ∈ Finset.univ.filter (fun k : Fin c.K => k.val < 2*c.K/3), B k)/c.K) +
      (∑ k ∈ paperTailScales c, paperTailGate c k * B k)/c.K := by
  let P := fun k : Fin c.K => k.val < 2*c.K/3
  let G := fun k : Fin c.K => paperGate c buf k t * B k
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ P G
  have head : (∑ k ∈ Finset.univ.filter P, G k) =
      ((3/4)*paperGateFactor (buf t)) * ∑ k ∈ Finset.univ.filter P, B k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact congrArg (fun x : ℝ => x * B k) (if_pos (Finset.mem_filter.mp hk).2)
  have ix : Finset.univ.filter (fun k => ¬ P k) = paperTailScales c := by
    ext k
    simp [P,paperTailScales]
  have tail : (∑ k ∈ paperTailScales c, G k) = ∑ k ∈ paperTailScales c, paperTailGate c k * B k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hi := (Finset.mem_filter.mp hk).2
    exact congrArg (fun x : ℝ => x * B k) (if_neg (Nat.not_lt.mpr hi))
  change (∑ k, G k)/c.K = _
  rw [← hs,head,ix,tail,add_div,mul_div_assoc]

end
end Feedback
