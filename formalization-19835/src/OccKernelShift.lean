import OccKernelDef
import OccExpectBase

/-! Memorylessness makes the mean of a unit signal Lipschitz in the
starting lag, with Lipschitz constant equal to the branch rate. -/

namespace Feedback.OccKernel
noncomputable section

theorem geom_memoryless {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {f : Signal}
    (hf : UnitSignal f) (n : ℕ) :
    geom p f n = p*f (n+1)+(1-p)*geom p f (n+1) := by
  have hpos (d : ℕ) : 0 ≤ p*(1-p)^d := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hs := lag_summable hpos (weight_hasSum hp hp1).summable (OccFrozen.b_unit hf) n
  unfold geom
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, mul_one, Nat.zero_add]
  congr 1
  apply tsum_congr
  intro d
  rw [pow_succ, show n+(d+1+1)=n+1+(d+1) by omega]
  ring

theorem geom_shift {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {f : Signal}
    (hf : UnitSignal f) (n d : ℕ) : |geom p f (n+d)-geom p f n| ≤ (d:ℝ)*p := by
  have hone (t : ℕ) : |geom p f (t+1)-geom p f t| ≤ p := by
    rw [geom_memoryless hp hp1 hf t]
    have hdiff : |geom p f (t+1)-f (t+1)| ≤ 1 := by
      have hg := geom_unit hp hp1 hf (t+1)
      have h := hf (t+1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show geom p f (t+1) - (p*f (t+1)+(1-p)*geom p f (t+1)) =
      p*(geom p f (t+1)-f (t+1)) by ring, abs_mul, abs_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le hdiff
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ |geom p f (n+d+1)-geom p f (n+d)| + |geom p f (n+d)-geom p f n| :=
        abs_sub_le _ _ _
      _ ≤ p + (d:ℝ)*p := add_le_add (hone _) ih
      _ = _ := by push_cast; ring

end
end Feedback.OccKernel
