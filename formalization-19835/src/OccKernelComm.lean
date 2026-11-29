import OccKernelDef
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace Feedback.OccKernel
noncomputable section

/-- Two independent positive geometric lags may be applied in either order. -/
theorem geom_comm {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) {f : Signal} (hf : UnitSignal f) (n : ℕ) :
    geom p (geom q f) n = geom q (geom p f) n := by
  let w (r : ℝ) (d : ℕ) := r * (1-r)^d
  have wp (d : ℕ) : 0 ≤ w p d := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1) _)
  have wq (d : ℕ) : 0 ≤ w q d := mul_nonneg hq.le (pow_nonneg (sub_nonneg.mpr hq1) _)
  have hw : Summable (fun i : ℕ × ℕ => w p i.1 * w q i.2) :=
    (weight_hasSum hp hp1).summable.mul_of_nonneg
      (weight_hasSum hq hq1).summable wp wq
  let term (i j : ℕ) := w p i * w q j * f (n+(i+1)+(j+1))
  have hs : Summable (Function.uncurry term) := by
    apply Summable.of_nonneg_of_le _ _ hw
    · intro i
      exact mul_nonneg (mul_nonneg (wp i.1) (wq i.2)) (hf _).1
    · intro i
      exact mul_le_of_le_one_right (mul_nonneg (wp i.1) (wq i.2)) (hf _).2
  calc
    geom p (geom q f) n = ∑' i, ∑' j, term i j := by
      apply tsum_congr
      intro i
      change w p i * (∑' j, w q j * f (n+(i+1)+(j+1))) = ∑' j, term i j
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      exact (mul_assoc _ _ _).symm
    _ = ∑' j, ∑' i, term i j := hs.tsum_comm.symm
    _ = geom q (geom p f) n := by
      apply tsum_congr
      intro j
      change (∑' i, term i j) = w q j * ∑' i, w p i * f (n+(j+1)+(i+1))
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      dsimp only [term]
      rw [show n + (i+1) + (j+1) = n + (j+1) + (i+1) by omega]
      ring

end
end Feedback.OccKernel
