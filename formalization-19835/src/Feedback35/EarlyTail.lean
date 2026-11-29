import Feedback35.Cube.Objective

namespace Feedback.Cube.New35
open Set

/-- A bound on the unreduced tail for the initial time interval. -/
theorem early_tail_bound {u v : ℝ} (hu : u ∈ Icc (1/4:ℝ) 4) (hv : v ∈ Icc (1/4:ℝ) 4) :
    tailBound u v ≤ 3 := by
  let w := tailRatio u v
  let k := tailK w
  have hvpos : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  have hw : 0 ≤ w := le_min (by norm_num) (div_nonneg (le_max_left _ _) (by positivity))
  have hw' : w ≤ 1/4 := min_le_left _ _
  have hk₀ : 0 ≤ k := by
    change 0 ≤ w * (2 - 3*w) * (250000/344997)
    exact mul_nonneg (mul_nonneg hw (by linarith)) (by norm_num)
  have hk : k ≤ 1 := by
    change w * (2 - 3*w) * (250000/344997) ≤ 1
    calc
      _ ≤ (1/4 : ℝ) * 2 * 1 := by gcongr <;> first | assumption | linarith
      _ ≤ _ := by norm_num
  have num₁ : posPart (v-u)^2 ≤ 16 := by
    have he : posPart (v-u) ≤ 4 := max_le (by norm_num) (by linarith [hu.1,hv.2])
    nlinarith [sq_nonneg (posPart (v-u)), mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 4+posPart (v-u) by linarith [show 0 ≤ posPart (v-u) from le_max_left _ _])]
  have num₂ : (1+w)^2 + (1-4*w)*(1+k) ≤ 4 := by
    have h₁ : (1+w)^2 ≤ (5/4:ℝ)^2 := by gcongr; linarith
    have h₂ : (1-4*w)*(1+k) ≤ (1:ℝ)*2 := by gcongr <;> linarith
    linarith
  have numerator : posPart (v-u)^2 * ((1+w)^2 + (1-4*w)*(1+k)) ≤ 64 := by
    calc
      _ ≤ (16:ℝ)*4 := by
        exact mul_le_mul num₁ num₂ (add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) (by linarith))) (by norm_num)
      _ = _ := by norm_num
  have den : 1/2 ≤ (1-w)^2 - w^2*k := by
    have h₁ : (3/4:ℝ)^2 ≤ (1-w)^2 := by gcongr; linarith
    have h₂ : w^2*k ≤ (1/4:ℝ)^2*1 := by gcongr
    linarith
  change _ / (64 * ((1-w)^2 - w^2*k)) ≤ 3
  exact (div_le_iff₀ (by linarith only [den])).mpr (by linarith only [numerator,den])

end Feedback.Cube.New35
