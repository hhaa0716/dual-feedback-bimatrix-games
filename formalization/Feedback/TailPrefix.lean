import Feedback.Failure

/-! The cutoff envelope and variance correction on unit tail coordinates. -/
namespace Feedback

open MeasureTheory Set
open scoped Interval

private theorem int_prefix_le_total {p : ℝ} {f : ℝ → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : IntervalIntegrable f volume 0 1)
    (hf0 : ∀ t ∈ Icc 0 1, 0 ≤ f t) :
    (∫ t in (0:ℝ)..p, f t) ≤ ∫ t in (0:ℝ)..1, f t := by
  have hleft : [[(0:ℝ),p]] ⊆ [[(0:ℝ),1]] := by
    rw [uIcc_of_le hp, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hp'
  have hright : [[p,(1:ℝ)]] ⊆ [[(0:ℝ),1]] := by
    rw [uIcc_of_le hp', uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hp le_rfl
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set hleft) (hf.mono_set hright)
  have hnn : 0 ≤ ∫ t in p..1, f t :=
    intervalIntegral.integral_nonneg hp' (fun t ht => hf0 t ⟨hp.trans ht.1, ht.2⟩)
  linarith

/-- Each admissible cutoff and each nonnegative square-integrable tail profile
obey the centered quadratic bound. Only the kernel must be continuous. -/
theorem tail_prefix {u v a γ p : ℝ} {c h : ℝ → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hγ : 0 < γ)
    (hh : ContinuousOn h [[(0:ℝ),1]])
    (hc : IntervalIntegrable c volume 0 1)
    (he2 : IntervalIntegrable (fun t => (c t-v)^2) volume 0 1)
    (hc0 : ∀ t ∈ Icc 0 1, 0 ≤ c t)
    (hv : (∫ t in (0:ℝ)..1, c t) = v) :
    let g := fun t => max (h t-a) 0
    let G := ∫ t in (0:ℝ)..1, g t
    let w := v-(∫ t in (0:ℝ)..p, c t)
    (u+(∫ t in (0:ℝ)..p, h t*c t))*w - 2*γ*(∫ t in (0:ℝ)..1, (c t-v)^2) ≤
      w*(u+a*v+v*G) - w^2*(a-(∫ t in (0:ℝ)..1, (g t-G)^2)/(8*γ)) := by
  intro g G w
  let e := fun t => c t-v
  have hg : ContinuousOn g [[(0:ℝ),1]] := (hh.sub continuousOn_const).sup continuousOn_const
  have hgI := hg.intervalIntegrable (μ := volume)
  have he : IntervalIntegrable e volume 0 1 := hc.sub intervalIntegrable_const
  have hb : ContinuousOn (fun t => g t - G) [[(0:ℝ),1]] := hg.sub continuousOn_const
  have he0 : timeMean 1 e = 0 := by
    simp [timeMean, e, intervalIntegral.integral_sub hc intervalIntegrable_const, hv]
  have hs := tail_square_mean (by norm_num) hγ (fun t => g t-G) e w G
    (he.continuousOn_mul hb) he ((hb.pow 2).intervalIntegrable (μ := volume)) he2 he0
  simp only [timeMean, div_one, sub_add_cancel] at hs
  have hleft : [[(0:ℝ),p]] ⊆ [[(0:ℝ),1]] := by
    rw [uIcc_of_le hp, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hp'
  have hw : 0 ≤ w := by
    dsimp [w]
    rw [← hv]
    exact sub_nonneg.mpr (int_prefix_le_total hp hp' hc hc0)
  have hgc := hc.continuousOn_mul hg
  have hwhole := int_prefix_le_total hp hp' hgc
    (fun t ht => mul_nonneg (le_max_right _ _) (hc0 t ht))
  have hpc := hc.mono_set hleft
  have hpg := hgc.mono_set hleft
  have hcomp := intervalIntegral.integral_mono_on hp ((hc.continuousOn_mul hh).mono_set hleft)
    ((hpc.const_mul a).add hpg) (fun t ht => by
      change h t*c t ≤ a*c t+g t*c t
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by have hmax : h t-a ≤ g t := le_max_left _ _; linarith)
        (hc0 t ⟨ht.1, ht.2.trans hp'⟩))
  change (∫ t in (0:ℝ)..p, h t*c t) ≤ (∫ t in (0:ℝ)..p, a*c t + g t*c t) at hcomp
  rw [intervalIntegral.integral_add (hpc.const_mul a) hpg, intervalIntegral.integral_const_mul] at hcomp
  have hsplit : (∫ t in (0:ℝ)..1, g t*c t) = (∫ t in (0:ℝ)..1, g t*e t)+v*G := by
    calc
      _ = ∫ t in (0:ℝ)..1, g t*e t+v*g t := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp [e]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (he.continuousOn_mul hg) (hgI.const_mul v),
          intervalIntegral.integral_const_mul]
  rw [hsplit] at hwhole
  have hbound : (∫ t in (0:ℝ)..p, h t*c t) ≤
      a*(v-w)+(∫ t in (0:ℝ)..1, g t*e t)+v*G := by
    dsimp [w]
    linarith
  have hm := mul_le_mul_of_nonneg_right hbound hw
  change (u+_)*w - 2*γ*(∫ t in (0:ℝ)..1, e t^2) ≤ _
  have hγ' : (8*γ) ≠ 0 := by positivity
  field_simp [hγ'] at hs ⊢
  nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ 8*γ by positivity), hs]

end Feedback
