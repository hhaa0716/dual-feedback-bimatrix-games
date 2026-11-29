import OccFilterTrackingNodes
import OccFilterTrackingSum

noncomputable section
namespace Feedback.OccFilter

/-- Comparison between the exponential convolution and the Euler delay law at
    every physical time. Its error is bounded independently of the horizon. -/
theorem filter_ge_geom (α init : ℝ) {h : ℝ} (hh : 0 < h)
    (a : ℕ → ℝ) (ha : ∀ j, 1/4 ≤ a j ∧ a j ≤ 4) (hi : 1/4 ≤ init)
    (hp : 0 ≤ h*α) (hp' : h*α ≤ 1) (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    1/4 + geomSum (h*α) (fun j => a j - 1/4) n - (15/2)*(h*α) ≤
      filterConvolution α init (cellSignal h a) (((n:ℝ)+θ)*h) := by
  let u := fun j => a j - 1/4
  have hu (j : ℕ) : 0 ≤ u j := sub_nonneg.mpr (ha j).1
  have hu' (j : ℕ) : u j ≤ 15/4 := by dsimp [u]; linarith [(ha j).2]
  apply filter_ge_recurrence α init hh a ha hi hp hp' (geomSum (h*α) u)
  · exact geomSum_zero _ _
  · intro j
    exact geomSum_succ (h*α) u j
  · exact geomSum_nonneg hp hp' hu
  · exact geomSum_le hp hp' (by norm_num) hu'
  · exact hθ
  · exact hθ'

end Feedback.OccFilter
