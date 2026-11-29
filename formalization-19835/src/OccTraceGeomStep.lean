import OccKernelDef

/-! The geometric lag kernel includes at least one elapsed step.
Splitting off the first possible delay yields the one-step filter update. -/
noncomputable section
namespace Feedback.OccTrace
open OccKernel

theorem geom_step {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (f : Signal)
    (hf : UnitSignal f) (d : ℕ) :
    geom p f d = p*f (d+1) + (1-p)*geom p f (d+1) := by
  let a (k : ℕ) := p*(1-p)^k*f (d+(k+1))
  have hw (k : ℕ) : 0 ≤ p*(1-p)^k :=
    mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp') k)
  have hs : Summable a := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hw k) (hf _).1)
    (fun k => mul_le_of_le_one_right (hw k) (hf _).2)
    (weight_hasSum hp hp').summable
  change (∑' k, a k) = _
  rw [hs.tsum_eq_zero_add]
  have haz : a 0 = p*f (d+1) := by simp [a]
  rw [haz]
  congr 1
  unfold geom
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp only [a]
  rw [pow_succ, show d+(k+1+1)=d+1+(k+1) by omega]
  ring

/-- All lags strictly exceed the present index. The entire geometric
average is therefore its common prehistory value once that tail is reached. -/
theorem geom_tail_const {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (f : Signal) (d : ℕ) (v : ℝ) (htail : ∀ e, d < e → f e = v) :
    geom p f d = v := by
  unfold geom
  have hh (k : ℕ) : f (d+(k+1)) = v := htail _ (by omega)
  simp_rw [hh]
  rw [tsum_mul_right, (weight_hasSum hp hp').tsum_eq, one_mul]

end Feedback.OccTrace
