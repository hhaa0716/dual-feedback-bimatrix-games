import Feedback35.Cube.Objective

/-! A uniform majorant for the initial segment, before the occupancy bound
applies. Only the upper bound on each of the 24 trapezoidal nodes is used. -/
noncomputable section
namespace Feedback.Cube.New35
open Set
open scoped BigOperators

private theorem early_trapezoid {a b : ℝ} (ha : a ≤ 6) (hb : b ≤ 6) :
    trapezoid24 a b ≤ 1 := by
  have atNode (i : Fin 23) :
      posPart (((23 - (i.val : ℝ))/24)*a + (((i.val : ℝ)+1)/24)*b)/192 ≤ 6/192 := by
    have hi : (i.val : ℝ) ≤ 23 := by exact_mod_cast i.isLt.le
    have h₁ := mul_le_mul_of_nonneg_left ha
      (show 0 ≤ (23 - (i.val : ℝ))/24 by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ ((i.val : ℝ)+1)/24 by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact max_le (by norm_num) (by linarith only [h₁,h₂])
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 23))) (fun i _ => atNode i)
  norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  have h₁ : posPart a ≤ 6 := max_le (by norm_num) ha
  have h₂ : posPart b ≤ 6 := max_le (by norm_num) hb
  unfold trapezoid24
  linarith only [h₁,h₂,hsum]

private theorem early_head_tail {z u v : ℝ} (hu : u ∈ Icc (1/4:ℝ) 4)
    (hv : v ∈ Icc (1/4:ℝ) 4) (hTail : tailBound u v ≤ 3) :
    headAndTail z u v ≤ 20 := by
  let f := gate z
  have hf1 : 1 ≤ f := (gate_bounds z).1
  have hf2 : f ≤ 2 := (gate_bounds z).2.trans (by norm_num)
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have hf0 : 0 ≤ f := by linarith
  have hfu := mul_le_mul hf2 hu.2 hu0 (by norm_num : (0:ℝ) ≤ 2)
  have hfu0 := mul_nonneg hf0 hu0
  have hsum0 : 0 ≤ v+f*u := by linarith
  have hsum12 : v+f*u ≤ 12 := by linarith [hv.2]
  have hsquare : (v+f*u)^2 ≤ 144 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hsum12) (show 0 ≤ 12+(v+f*u) by linarith)]
  have hp : posPart (v+f*u-2*f) ≤ 12 := max_le (by norm_num) (by linarith)
  have hp0 : 0 ≤ posPart (v+f*u-2*f) := le_max_left _ _
  have hp2 : (posPart (v+f*u-2*f))^2 ≤ 144 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 12+posPart (v+f*u-2*f) by linarith)]
  have hfrac : (3*(v+f*u)^2 + posPart (v+f*u-2*f)^2 -
      4*posPart (v-f*u)^2)/(64*f) ≤ 9 := by
    apply (div_le_iff₀ (by linarith : 0 < 64*f)).mpr
    linarith only [hf1,hsquare,hp2,sq_nonneg (posPart (v-f*u))]
  have htrap := early_trapezoid
    (show (v+f*u-2*f)/2 ≤ 6 by linarith)
    (show (v-f*u)/2 ≤ 6 by linarith [hv.2])
  change f*u/8-v/8+_+_+_-f*u^2/10-v^2/10 ≤ 20
  linarith only [hfu,hv0,hfrac,htrap,hTail,mul_nonneg hf0 (sq_nonneg u),sq_nonneg v]

theorem early_global_of_bounds {z u v : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4)
    (hu : u ∈ Icc (1/4:ℝ) 4) (hv : v ∈ Icc (1/4:ℝ) 4)
    (head : |headMultiplier z v| ≤ 6) (tail : |tailMultiplier v| ≤ 1)
    (tail_gain : tailBound u v ≤ 3) : finalObjective z u v ≤ 100 := by
  have hH : -(headMultiplier z v*(u-z)) ≤ 24 := by
    have delta : |u-z| ≤ 4 := abs_le.mpr ⟨by linarith [hu.1,hz.2],by linarith [hu.2,hz.1]⟩
    have h := mul_le_mul head delta (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 6)
    rw [← abs_mul] at h
    exact (neg_le_abs _).trans (by linarith only [h])
  have hT : -(tailMultiplier v*(z-v)) ≤ 4 := by
    have delta : |z-v| ≤ 4 := abs_le.mpr ⟨by linarith [hz.1,hv.2],by linarith [hz.2,hv.1]⟩
    have h := mul_le_mul tail delta (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [← abs_mul] at h
    exact (neg_le_abs _).trans (by linarith only [h])
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have hf2 : gate z ≤ 2 := (gate_bounds z).2.trans (by norm_num)
  have hf0 : 0 ≤ gate z := (by norm_num : (0:ℝ) ≤ 1).trans (gate_bounds z).1
  have htheta0 : 0 ≤ min (1/2:ℝ) (4*posPart (z-3/4)) :=
    le_min (by norm_num) (mul_nonneg (by norm_num) (le_max_left _ _))
  have htheta1 : min (1/2:ℝ) (4*posPart (z-3/4)) ≤ 1/2 := min_le_left _ _
  have hs2 : (1 - min (1/2:ℝ) (4*posPart (z-3/4)))^2 ≤ 1 := by
    nlinarith only [mul_nonneg htheta0 (show 0 ≤ 2-min (1/2:ℝ) (4*posPart (z-3/4)) by linarith)]
  have hg := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 5/1536*gate z by positivity)
  have he : generalVariance z/(1-5*lossB) ≤ 1 := by
    apply (div_le_iff₀ variance_denominator_pos).mpr
    unfold generalVariance lossB
    linarith only [hg,hf2]
  have hfu := mul_le_mul hf2 hu.2 hu0 (by norm_num : (0:ℝ) ≤ 2)
  have hu2 : u^2 ≤ 16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 4+u by linarith)]
  have hv2 : v^2 ≤ 16 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) (show 0 ≤ 4+v by linarith)]
  have hfu2 := mul_le_mul hf2 hu2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hfu hv.2)
    (show 0 ≤ lossA by norm_num [lossA])
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hfu2 hv2)
    (show 0 ≤ lossB by norm_num [lossB])
  apply (finalObjective_le_base hu0).trans ((base_le_generalVariance z u v).trans ?_)
  unfold baseWithVariance
  dsimp only
  have hh := early_head_tail (z := z) hu hv tail_gain
  norm_num only [lossA,lossB] at h₁ h₂ he ⊢
  linarith only [h₁,h₂,he,hH,hT,hh]

end Feedback.Cube.New35
