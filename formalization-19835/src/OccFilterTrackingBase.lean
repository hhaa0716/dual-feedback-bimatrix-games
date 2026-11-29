import Feedback.Interpolation

noncomputable section
open MeasureTheory
open scoped Interval
namespace Feedback.OccFilter

private theorem convolution_scale_four (α init h t : ℝ) (a : ℕ → ℝ) :
    filterConvolution α init (cellSignal h a) t =
      4 * filterConvolution α (init / 4) (cellSignal h (fun j => a j / 4)) t := by
  have integral_scale :
      (∫ τ in (0:ℝ)..t, impulse α τ t * cellSignal h a τ) =
        4 * ∫ τ in (0:ℝ)..t, impulse α τ t * cellSignal h (fun j => a j / 4) τ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ _
    unfold cellSignal
    ring
  unfold filterConvolution
  rw [integral_scale]
  ring

/-- Exact interpolation over a clock cell for the bounded, unnormalised
    slope observations used by the occupancy certificate. -/
theorem filter_cell_four (α init : ℝ) {h : ℝ} (hh : 0 < h)
    (a : ℕ → ℝ) (ha : ∀ j, 1/4 ≤ a j ∧ a j ≤ 4)
    (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    filterConvolution α init (cellSignal h a) (((n:ℝ)+θ)*h) =
      Real.exp (-(θ*(h*α))) * filterConvolution α init (cellSignal h a) (n*h) +
      (1-Real.exp (-(θ*(h*α))))*a n := by
  have hb (j : ℕ) : |a j / 4| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(ha j).1], by linarith [(ha j).2]⟩
  rw [convolution_scale_four α init h (((n:ℝ)+θ)*h) a,
    convolution_scale_four α init h ((n:ℝ)*h) a,
    filterConvolution_cellSignal α (init/4) hh (fun j => a j / 4) hb n hθ hθ']
  ring

end Feedback.OccFilter
