import OccDensityMax

/-! The column is fixed before its ancestry is sampled. Iterating the
uniform mixture can be replaced by retaining the slowest sampled scale,
and the expected deficit at that scale satisfies a product bound. -/

namespace Feedback.OccKernel

/-- The first scale is uniform. Conditional on that scale, collapsing the
next `k` delays to the slowest scale costs at most `k * δ`. -/
theorem max_deficit_of_merge {K : ℕ} [NeZero K] (G : Fin K → LagKernel)
    {f : Signal} (k n : ℕ) (δ : ℝ)
    (hrange : ∀ i, G i f n ∈ Set.Icc 0 1)
    (hmerge : ∀ i, |G i ((uniformKernel G)^[k] f) n -
        maxTransition^[k] (fun j => G j f n) i| ≤ (k : ℝ)*δ) :
    (uniformKernel G)^[k+1] f n ≤ 1-(1-uniformKernel G f n)^(k+1) + (k : ℝ)*δ := by
  rw [Function.iterate_succ_apply' (f:=uniformKernel G)]
  let d := fun j => G j f n
  change meanRank (fun i => G i ((uniformKernel G)^[k] f) n) ≤
    1-(1-meanRank d)^(k+1) + (k : ℝ)*δ
  calc
    _ ≤ meanRank (fun i => maxTransition^[k] d i + (k : ℝ)*δ) := by
      apply meanRank_mono
      intro i
      exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hmerge i))
    _ = meanRank (maxTransition^[k] d) + (k : ℝ)*δ := by
      rw [meanRank_add, meanRank_const]
    _ ≤ _ := add_le_add_left (Occ35.mean_maxTransition_deficit d hrange k) _

end Feedback.OccKernel
