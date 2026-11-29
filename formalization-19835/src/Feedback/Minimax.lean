import Mathlib.Topology.Sion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Tactic.Ring

/-! Finite real matrix minimax. The rows maximize and the columns minimize.
The application of Sion uses the column variable first. The finite-sum
linear-functional construction follows the local Paper01.GameAlternative. -/

namespace Feedback.Minimax

open Finset Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private noncomputable def dot {α : Type*} [Fintype α] (c : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, c i • (LinearMap.proj i : (α → ℝ) →ₗ[ℝ] ℝ)

private theorem dot_apply {α : Type*} [Fintype α] (c x : α → ℝ) :
    dot c x = ∑ i, c i * x i := by
  simp [dot, LinearMap.sum_apply, LinearMap.smul_apply]

private noncomputable def payoff (M : ι → κ → ℝ) (y : κ → ℝ) (π : ι → ℝ) : ℝ :=
  dot (fun i => dot (M i) y) π

private theorem payoff_swap (M : ι → κ → ℝ) (y : κ → ℝ) (π : ι → ℝ) :
    payoff M y π = dot (fun j => dot (fun i => M i j) π) y := by
  simp only [payoff, dot_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- The optimal row and column distributions with a common guaranteed value.
Testing pure deviations suffices by linearity. -/
theorem exists_saddle [Nonempty ι] [Nonempty κ] (M : ι → κ → ℝ) :
    ∃ π ∈ stdSimplex ℝ ι, ∃ y ∈ stdSimplex ℝ κ, ∃ v : ℝ,
      (∀ i, (∑ j, M i j * y j) ≤ v) ∧ (∀ j, v ≤ ∑ i, π i * M i j) := by
  classical
  have hπ : (stdSimplex ℝ ι).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
  have hy : (stdSimplex ℝ κ).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary κ)⟩
  have hcy (π : ι → ℝ) : Continuous (fun y => payoff M y π) := by
    simp only [payoff_swap]
    apply LinearMap.continuous_on_pi
  have hqy (π : ι → ℝ) : QuasiconvexOn ℝ (stdSimplex ℝ κ) (fun y => payoff M y π) := by
    simp only [payoff_swap]
    exact ((dot _).convexOn (convex_stdSimplex ℝ κ)).quasiconvexOn
  have hcπ (y : κ → ℝ) : Continuous (payoff M y) := (dot _).continuous_on_pi
  have hqπ (y : κ → ℝ) : QuasiconcaveOn ℝ (stdSimplex ℝ ι) (payoff M y) :=
    ((dot _).concaveOn (convex_stdSimplex ℝ ι)).quasiconcaveOn
  obtain ⟨y, hym, π, hπm, h⟩ := Sion.exists_isSaddlePointOn hy
    (convex_stdSimplex ℝ κ) (isCompact_stdSimplex ℝ κ)
    (fun π _ => (hcy π).continuousOn.lowerSemicontinuousOn) (fun π _ => hqy π)
    (convex_stdSimplex ℝ ι) hπ (isCompact_stdSimplex ℝ ι)
    (fun y _ => (hcπ y).continuousOn.upperSemicontinuousOn) (fun y _ => hqπ y)
  refine ⟨π, hπm, y, hym, payoff M y π, ?_, ?_⟩
  · intro i
    have hi := h y hym (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    simpa [payoff, dot_apply, Pi.single_apply] using hi
  · intro j
    have hj := h (Pi.single j 1) (single_mem_stdSimplex ℝ j) π hπm
    rw [payoff_swap M (Pi.single j 1)] at hj
    simpa [dot_apply, Pi.single_apply, mul_comm] using hj

#print axioms exists_saddle

end Feedback.Minimax
