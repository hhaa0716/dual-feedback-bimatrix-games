import OccKernelShift
import OccKernelComm
import OccKernelMoment

/-! Replacing two independent geometric lags by the one with the slower rate
changes the expectation of a unit signal by at most the ratio of the rates. -/

namespace Feedback.OccKernel
noncomputable section

theorem geom_shift_average {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) {f : Signal} (hf : UnitSignal f) (n : ℕ) :
    |geom q (geom p f) n - geom p f n| ≤ p / q := by
  let w (d : ℕ) := q*(1-q)^d
  have hw (d : ℕ) : 0 ≤ w d := mul_nonneg hq.le (pow_nonneg (sub_nonneg.mpr hq1) _)
  have hwSum : HasSum w 1 := weight_hasSum hq hq1
  let baseline (d : ℕ) := w d * geom p f n
  let shifted (d : ℕ) := w d * geom p f (n+(d+1))
  let err (d : ℕ) := (w d * ((d:ℝ)+1)) * p
  have hb : HasSum baseline (geom p f n) := by
    simpa only [one_mul, baseline] using hwSum.mul_right (geom p f n)
  have hs : Summable shifted := by
    apply Summable.of_nonneg_of_le (f := w) _ _ hwSum.summable
    · intro d
      exact mul_nonneg (hw d) (geom_unit hp hp1 hf _).1
    · intro d
      exact mul_le_of_le_one_right (hw d) (geom_unit hp hp1 hf _).2
  have he : HasSum err (p/q) := by
    simpa only [err, w, one_div, div_eq_mul_inv, one_mul, mul_comm p q⁻¹] using
      (geom_first_moment hq hq1).mul_right p
  have hdiff (d : ℕ) : |shifted d - baseline d| ≤ err d := by
    have hd := geom_shift hp hp1 hf n (d+1)
    rw [Nat.cast_succ] at hd
    dsimp only [shifted, baseline, err]
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw d)]
    exact (mul_le_mul_of_nonneg_left hd (hw d)).trans_eq (mul_assoc _ _ _).symm
  have hneg := (hb.summable.sub hs).tsum_le_tsum
      (fun d => show baseline d - shifted d ≤ err d by
        linarith only [(abs_le.mp (hdiff d)).1]) he.summable
  have hpos := (hs.sub hb.summable).tsum_le_tsum
      (fun d => (le_abs_self (shifted d - baseline d)).trans (hdiff d)) he.summable
  rw [hb.summable.tsum_sub hs, hb.tsum_eq, he.tsum_eq] at hneg
  rw [hs.tsum_sub hb.summable, hb.tsum_eq, he.tsum_eq] at hpos
  change |(∑' d, shifted d) - geom p f n| ≤ p/q
  exact abs_le.mpr ⟨by linarith only [hneg], hpos⟩

theorem geom_pair {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q)
    (hq1 : q ≤ 1) {f : Signal} (hf : UnitSignal f) (n : ℕ) :
    |geom p (geom q f) n - geom (min p q) f n| ≤ min p q / max p q := by
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq, geom_comm hp hp1 hq hq1 hf n]
    exact geom_shift_average hp hp1 hq hq1 hf n
  · rw [min_eq_right hqp, max_eq_left hqp]
    exact geom_shift_average hq hq1 hp hp1 hf n

end
end Feedback.OccKernel
