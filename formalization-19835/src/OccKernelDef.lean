import OccKernel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Distribution of the positive geometric lag in one actual branch. -/

namespace Feedback.OccKernel
noncomputable section

def geom (p : ℝ) (f : Signal) (n : ℕ) : ℝ :=
  ∑' d : ℕ, p*(1-p)^d * f (n+(d+1))

theorem weight_hasSum {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    HasSum (fun d : ℕ => p*(1-p)^d) 1 := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr h1) (by linarith : 1-p < 1)).mul_left p
  simpa only [sub_sub_cancel, mul_inv_cancel₀ hp.ne'] using h

theorem geom_unit {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) {f : Signal} (hf : UnitSignal f) :
    UnitSignal (geom p f) := by
  intro n
  have hw (d : ℕ) : 0 ≤ p*(1-p)^d := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr h1) _)
  have h0 (d : ℕ) : 0 ≤ p*(1-p)^d * f (n+(d+1)) := mul_nonneg (hw d) (hf _).1
  have hb (d : ℕ) : p*(1-p)^d * f (n+(d+1)) ≤ p*(1-p)^d :=
    mul_le_of_le_one_right (hw d) (hf _).2
  have h := weight_hasSum hp h1
  exact ⟨tsum_nonneg h0, ((Summable.of_nonneg_of_le h0 hb h.summable).tsum_le_tsum hb
    h.summable).trans h.tsum_eq.le⟩

end
end Feedback.OccKernel
