import Feedback.ApproximateMeterBasic

/-! Integer cross multiplication at all rational acceptance thresholds.
A comparison returns the Boolean flag of the integer comparator. No
normalization of the readback upper value is necessary. -/
namespace Feedback.HostComparison
open ApproximateMeter ApproximatePrimitives

def le (a b : ℤ × ℤ) : Charged Bool :=
  let x := op .mul a.1 b.2
  let y := op .mul b.1 a.2
  ⟨decide (x.value ≤ y.value),x.ticks+y.ticks+cost .le x.value y.value⟩

def fixed (t : ℚ) : ℤ × ℤ := (t.num,t.den)

theorem le_value (a b : ℤ × ℤ) (ha : 0 < a.2) (hb : 0 < b.2) :
    (le a b).value = decide ((a.1:ℚ)/a.2 ≤ (b.1:ℚ)/b.2) := by
  change decide (a.1*b.2 ≤ b.1*a.2) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

theorem fixed_value (t : ℚ) : ((fixed t).1:ℚ)/(fixed t).2 = t := by
  simpa [fixed] using Rat.num_div_den t

def Bound (v : ℤ × ℤ) (b : ℕ) : Prop :=
  |v.1| ≤ (2:ℤ)^b ∧ |v.2| ≤ (2:ℤ)^b

theorem le_ticks (a b : ℤ × ℤ) (u v : ℕ) (ha : Bound a u) (hb : Bound b v) :
    (le a b).ticks ≤ 3*(u+v+2)^2 := by
  have hu : (2:ℤ)^u ≤ 2^(u+v) := by exact pow_le_pow_right₀ (by decide) (by omega)
  have hv : (2:ℤ)^v ≤ 2^(u+v) := by exact pow_le_pow_right₀ (by decide) (by omega)
  have hp (x y : ℤ) (hx : |x| ≤ (2:ℤ)^u) (hy : |y| ≤ (2:ℤ)^v) :
      |x*y| ≤ (2:ℤ)^(u+v) := by
    rw [abs_mul,pow_add]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have h₁ := costBound_of_abs .mul _ _ (u+v) (ha.1.trans hu) (hb.2.trans hv)
  have h₂ := costBound_of_abs .mul _ _ (u+v) (hb.1.trans hv) (ha.2.trans hu)
  have h₃ := costBound_of_abs .le _ _ (u+v) (hp _ _ ha.1 hb.2)
    (show |b.1*a.2| ≤ (2:ℤ)^(u+v) by rw [mul_comm]; exact hp _ _ ha.2 hb.1)
  change cost .mul _ _ + cost .mul _ _ + cost .le (a.1*b.2) (b.1*a.2) ≤ _
  omega

end Feedback.HostComparison

