import Feedback35.Cube.Objective

/-! Uniform bounds for the two correction multipliers throughout the cube. -/
namespace Feedback.Cube.New35
noncomputable section

private theorem pos_box {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ b) :
    0 ≤ posPart x ∧ posPart x ≤ b :=
  ⟨le_max_left _ _, max_le hb hx⟩

private theorem clamped {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ min 1 x ∧ min 1 x ≤ 1 :=
  ⟨le_min (by norm_num) hx, min_le_left _ _⟩

private theorem early_head_potential {z v : ℝ}
    (hz : z ∈ Set.Icc (1/4:ℝ) 4) (hv : v ∈ Set.Icc (1/4:ℝ) 4) :
    |headPotential z v| ≤ 1 := by
  rcases hz with ⟨hz₀,hz₁⟩
  rcases hv with ⟨hv₀,hv₁⟩
  have h (x : ℝ) (hx : x ≤ 4) := pos_box (by norm_num : (0:ℝ) ≤ 4) hx
  obtain ⟨a,a'⟩ := h (z-1) (by linarith)
  obtain ⟨b,b'⟩ := h (z-5/4) (by linarith)
  obtain ⟨c,c'⟩ := h (v-1) (by linarith)
  obtain ⟨d,d'⟩ := h (v-5/4) (by linarith)
  obtain ⟨e,e'⟩ := h (v-3/2) (by linarith)
  obtain ⟨f,f'⟩ := h (v-z) (by linarith)
  obtain ⟨g,g'⟩ := clamped (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) f)
  unfold headPotential
  apply abs_le.mpr
  constructor <;> linarith

theorem early_head_multiplier {z v : ℝ}
    (hz : z ∈ Set.Icc (1/4:ℝ) 4) (hv : v ∈ Set.Icc (1/4:ℝ) 4) :
    |headMultiplier z v| ≤ 6 := by
  obtain ⟨p,p'⟩ := abs_le.mp (early_head_potential hz hv)
  rcases hz with ⟨hz₀,hz₁⟩
  rcases hv with ⟨hv₀,hv₁⟩
  obtain ⟨hg,hg'⟩ := gate_bounds z
  have gz : 0 ≤ gate z * z := mul_nonneg (by linarith) (by linarith)
  have gz' : gate z * z ≤ 8 :=
    (mul_le_mul hg' hz₁ (by linarith) (by norm_num)).trans (by norm_num)
  obtain ⟨a,a'⟩ := pos_box (by norm_num : (0:ℝ) ≤ 12)
    (show v+gate z*z-2*gate z ≤ 12 by linarith)
  obtain ⟨b,b'⟩ := pos_box (by norm_num : (0:ℝ) ≤ 4)
    (show v-gate z*z ≤ 4 by linarith)
  obtain ⟨c,c'⟩ := pos_box (by norm_num : (0:ℝ) ≤ 4)
    (show v-z ≤ 4 by linarith)
  have hx := clamped (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (show 0 ≤ posPart (z-7/8) from le_max_left _ _))
  have hy := clamped (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) c)
  have ht := mul_nonneg (div_nonneg (by linarith : 0 ≤ gate z) (by norm_num : (0:ℝ) ≤ 128)) hx.1
  have ht' := mul_le_mul (div_le_div_of_nonneg_right hg' (by norm_num : (0:ℝ) ≤ 128))
    hx.2 hx.1 (by norm_num)
  have ht₂ := mul_nonneg ht (add_nonneg (by norm_num : (0:ℝ) ≤ 1) hy.1)
  have ht₂' := mul_le_mul ht' (add_le_add_left hy.2 1) (by linarith [hy.1]) (by norm_num)
  unfold headMultiplier
  dsimp only
  apply abs_le.mpr
  constructor <;> linarith

private theorem early_hinge {v t : ℝ} (hv : v ≤ 4) (ht : 1 ≤ t) :
    -16 ≤ hingeDifference v t ∧ hingeDifference v t ≤ 16 := by
  have sq (x : ℝ) (hx : x ≤ 4) : 0 ≤ (posPart x)^2 ∧ (posPart x)^2 ≤ 16 := by
    obtain ⟨h,h'⟩ := pos_box (by norm_num : (0:ℝ) ≤ 4) hx
    exact ⟨sq_nonneg _, by nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 4 + posPart x by linarith)]⟩
  obtain ⟨a,a'⟩ := sq (v-t+1/4) (by linarith)
  obtain ⟨b,b'⟩ := sq (v-t-1/4) (by linarith)
  unfold hingeDifference
  constructor <;> linarith

theorem early_tail_multiplier {v : ℝ} (hv : v ∈ Set.Icc (1/4:ℝ) 4) :
    |tailMultiplier v| ≤ 1 := by
  rcases hv with ⟨hv₀,hv₁⟩
  obtain ⟨a,a'⟩ := early_hinge hv₁ (le_refl (1:ℝ))
  obtain ⟨b,b'⟩ := early_hinge hv₁ (by norm_num : (1:ℝ) ≤ 5/4)
  obtain ⟨c,c'⟩ := early_hinge hv₁ (by norm_num : (1:ℝ) ≤ 3/2)
  unfold tailMultiplier tailPotential
  apply abs_le.mpr
  constructor <;> linarith

end
end Feedback.Cube.New35
