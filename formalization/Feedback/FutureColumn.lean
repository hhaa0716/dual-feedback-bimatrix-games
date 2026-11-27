import Feedback.Interpolation
import Feedback.Duality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The source-time separation can be evaluated on a column chosen at a
later observation. The column regret is taken at the continuous source
center, using its own maximum over all columns. -/
noncomputable section
open MeasureTheory
namespace Feedback.MatrixRun

variable {m n L : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K L (c.D m) c.h s value)

/-- Source-time threshold after scaling, clipping and interpolation. -/
def separationThreshold (t : ℕ) : ℝ :=
  let a := clipSlope s (z.rawSlope t)
  1/5*(1+a) - (clipA s + clipB s*a)
    - payoffScale s*clipPenalty s (decide (t < window c.h (c.H-1))) - c.mu

/-- Scaled source-time separation on column j. The gap uses the best
column of the exponential center at the specified point in the cell. -/
def continuousSeparationScore [Nonempty (Fin n)] (t : ℕ) (θ : ℝ) (j : Fin n) : ℝ :=
  let x := z.continuousCenter c t θ
  let a := clipSlope s (z.rawSlope t)
  let q := rowPay (feedbackRow s (z.firstDual t)) (fun i => z.R i j)
  let anchor := rowPay z.anchor (fun i => z.R i j)
  payoffScale s*(q - WeightedTest.base z.R x j + a * WeightedTest.gap z.C x j)
    - (max (1/5) (payoffScale s*anchor) - payoffScale s*anchor)/4

/-- All columns obey the same threshold, with the maximum taken at the
continuous center. Any tie in that maximum gives the same column regret. -/
theorem paper_continuous_best_separation [Nonempty (Fin n)]
    (hm : 0 < m) (hL : L ≤ c.T) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (t : ℕ) (ht : t < L) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (j : Fin n) :
    separationThreshold c z t ≤ continuousSeparationScore c z t θ j := by
  have hsep := z.paper_continuous_column_separation c hm hL hs hs' hv t ht θ hθ hθ' j
  let col := WeightedTest.base z.C (z.continuousCenter c t θ)
  have hbest := WeightedTest.le_top col (z.best t)
  have ha : 0 ≤ clipSlope s (z.rawSlope t) :=
    (by norm_num : (0:ℝ) ≤ 1/4).trans (clipSlope_mem hs hs').1
  have hk := (payoffScale_bounds hs hs').1.le
  apply le_trans hsep
  unfold continuousSeparationScore WeightedTest.gap
  dsimp only
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ hk
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ ha
  exact sub_le_sub_right hbest _

/-- For a fixed source, integrate over any measure on observations, for
example Lebesgue measure restricted to later times. A measurable selection
may depend on the later center. Only the weight needs to be integrable:
the score takes finitely many values. -/
theorem paper_future_column_integral [Nonempty (Fin n)] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (hm : 0 < m) (hL : L ≤ c.T) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (hv : s < value) (t : ℕ) (ht : t < L) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (pick : Ω → Fin n) (hpick : Measurable pick) (w : Ω → ℝ) (hw : Integrable w μ)
    (hw₀ : ∀ᵐ v ∂μ, 0 ≤ w v) :
    (∫ v, w v ∂μ) * separationThreshold c z t ≤
      ∫ v, w v * continuousSeparationScore c z t θ (pick v) ∂μ := by
  let score := continuousSeparationScore c z t θ
  have hmScore := (measurable_of_finite score).comp hpick
  have hi : Integrable (fun v => w v * score (pick v)) μ :=
    hw.mul_bdd hmScore.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun v => WeightedTest.le_top (fun j => ‖score j‖) (pick v)))
  rw [← integral_mul_const]
  apply integral_mono_ae (hw.mul_const _) hi
  filter_upwards [hw₀] with v hv₀
  exact mul_le_mul_of_nonneg_left
    (paper_continuous_best_separation c z hm hL hs hs' hv t ht θ hθ hθ' (pick v)) hv₀

end Feedback.MatrixRun
