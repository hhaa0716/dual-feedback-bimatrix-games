import Feedback.Clip

/-! Parameter comparison for an optional inexact-LP analysis. This file
checks constants and exit thresholds; it makes no termination claim. -/
namespace Feedback.SlackParameters
noncomputable section

def target : ℝ := 39703/200000
def inner : ℝ := target - 1/2^48
def tol : ℝ := 1/2^49
def ref (p : ℝ) := p*(1-1/5)/(1-p)
def bin (k : ℤ) (v : ℝ) := (k : ℝ)/2^40 < v ∧ v < ((k : ℝ)+1)/2^40

theorem thresholds :
    99/500 ≤ inner ∧ inner < target ∧ inner+tol ≤ target ∧ ref inner+tol ≤ ref target := by
  norm_num [inner,target,tol,ref]

/-- Each listed number is strictly inside the same cell at both target
parameters. The fixed-point outward endpoints for these literals coincide. -/
theorem shared_fixed_point_cells (p : ℝ) (hp : p = target ∨ p = inner) :
    bin 3999366580222 (reducedCap p) ∧ bin 2943679738 (clipA p) ∧
    bin 1772222182 (clipB p) ∧ bin 217865138624 (ref p) ∧
    bin 1098058417485 (payoffScale p) := by
  rcases hp with rfl | rfl <;>
    norm_num [bin,target,inner,reducedCap,rawCap,clipA,clipB,
      clipAmplitude,anchorLoss,payoffScale,ref]

end
end Feedback.SlackParameters
