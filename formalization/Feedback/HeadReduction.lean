import Feedback.HeadEnvelope
import Feedback.HeadWeight
import Feedback.HeadPrefix

/-! The Head Step 6 cutoff is the set selected by the same scale profile
whose variance is charged. -/
noncomputable section
namespace Feedback.HeadEnvelope
open MeasureTheory Set
open HeadWeight

def frozenD (f u v x : ℝ) : ℝ := (v+f*u-2*f)/2 + 3*f/2*((1-u)*x)

/-- Replacing the head by its mean generates a signed covariance with the
actual positive switching set. Equality of the two cutoffs is unnecessary. -/
theorem positive_head {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 L) (f v : ℝ) :
    let u := headMean c
    let P := active c f u v
    (∫ x in (0:ℝ)..L, max (switchValue c f u v x) 0) ≤
      (∫ x in (0:ℝ)..L, max (frozenD f u v x) 0) + (3*f/2)*pairing (deviation c) (weight P) := by
  intro u P
  let D := switchValue c f u v
  let D₀ := frozenD f u v
  let F := fun x => ∫ t in (0:ℝ)..x, deviation c t
  have ha : IntervalIntegrable (deviation c) volume 0 L := intervalIntegrable_const.sub hc
  have hp := active_measurable hc f u v
  have hP := pulse_int hp 0 L
  have hF : ContinuousOn F (uIcc 0 L) :=
    intervalIntegral.continuousOn_primitive_interval' ha left_mem_uIcc
  have hcD (x : ℝ) (hx : x ∈ Icc 0 L) : D x = D₀ x+(3*f/2)*F x := by
    change switchValue c f u v x = frozenD f u v x + (3*f/2)*(∫ t in (0:ℝ)..x, u-c t)
    have hs : uIcc 0 x ⊆ uIcc 0 L := by
      rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (0:ℝ) ≤ L)]
      exact Icc_subset_Icc le_rfl hx.2
    rw [switchValue, min_eq_left hx.2, max_eq_right hx.1,
      intervalIntegral.integral_sub intervalIntegrable_const (hc.mono_set hs),
      intervalIntegral.integral_const, smul_eq_mul]
    unfold frozenD
    ring
  have h0 : Continuous D₀ := by unfold D₀ frozenD; fun_prop
  have hD : ContinuousOn D (uIcc 0 L) := by
    apply (h0.continuousOn.add (continuousOn_const.mul hF)).congr
    intro x hx
    exact hcD x (by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ L)] using hx)
  have hDpos := (hD.sup (continuousOn_const (c := (0:ℝ)))).intervalIntegrable (μ := volume)
  have h0pos := (h0.sup (continuous_const (y := (0:ℝ)))).intervalIntegrable 0 L (μ := volume)
  have hprod := hP.continuousOn_mul hF
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ L)
    hDpos (h0pos.add (hprod.const_mul (3*f/2))) (by
      intro x hx
      change max (D x) 0 ≤ max (D₀ x) 0 + (3*f/2)*(F x*pulse P x)
      by_cases h : 0 < D x
      · have hm : x ∈ P := h
        rw [max_eq_left h.le, pulse, indicator_of_mem hm, mul_one, hcD x hx]
        linarith only [le_max_left (D₀ x) (0:ℝ)]
      · have hm : x ∉ P := h
        simp only [max_eq_right (le_of_not_gt h), pulse, indicator_of_notMem hm,
          mul_zero, add_zero, le_max_right])
  rw [intervalIntegral.integral_add h0pos (hprod.const_mul _),
    intervalIntegral.integral_const_mul (3*f/2)] at hm
  change _ ≤ _ + (3*f/2)*(∫ x in (0:ℝ)..L, (∫ y in (0:ℝ)..x, deviation c y)*pulse P x) at hm
  rw [prefix_swap ha hP] at hm
  exact hm

def centeredWeight (P : Set ℝ) (θ : ℝ) (x : ℝ) :=
  residual P θ x - mean (residual P θ)

def linearWeight (x : ℝ) := 1/3-x

theorem covariance_split {c : ℝ → ℝ} {P : Set ℝ} (hc : IntervalIntegrable c volume 0 L)
    (hP : MeasurableSet P) (θ : ℝ) :
    pairing (deviation c) (centeredWeight P θ) =
      pairing (deviation c) (weight P)-θ*pairing (deviation c) linearWeight := by
  let a := deviation c
  have ha : IntervalIntegrable a volume 0 L := intervalIntegrable_const.sub hc
  have hlin : Continuous linearWeight := continuous_const.sub continuous_id
  unfold centeredWeight
  change (∫ x in (0:ℝ)..L, a x * (residual P θ x-mean (residual P θ))) = _
  have he : (fun x => a x*(residual P θ x-mean (residual P θ))) =
      fun x => (a x*weight P x-θ*(a x*linearWeight x))-mean (residual P θ)*a x := by
    funext x
    unfold HeadWeight.residual linearWeight
    ring
  have hiw := ha.mul_continuousOn (weight_cont hP).continuousOn
  have hil := ha.mul_continuousOn hlin.continuousOn
  rw [he, intervalIntegral.integral_sub (hiw.sub (hil.const_mul θ)) (ha.const_mul _),
    intervalIntegral.integral_sub hiw (hil.const_mul θ), intervalIntegral.integral_const_mul θ,
    intervalIntegral.integral_const_mul (mean _)]
  change _ - mean _*(∫ x in (0:ℝ)..L, deviation c x) = _
  rw [deviation_centered hc, mul_zero, sub_zero]
  rfl

/-- Step 6 with the actual positive set and a shared closed variance bin.
At each fixed source time there is only one profile c in all three terms. -/
theorem switched_head_bin {c : ℝ → ℝ} {f v θ B E₀ d : ℝ}
    (hc : IntervalIntegrable c volume 0 L)
    (hcunit : ∀ x ∈ Icc 0 L, c x ∈ Icc (1/4) 4)
    (hf : 0 ≤ f) (hB : B < 1/5) (hd : 0 ≤ d) (hdI : d ≤ energy (deviation c))
    (hW : (135*f/1024)*variance (residual (active c f (headMean c) v) θ) ≤ E₀) :
    let u := headMean c
    let P := 3*f/4*(1/5-B)
    let E := E₀/(1-5*B)
    (3/16)*(∫ x in (0:ℝ)..L, max (switchValue c f u v x) 0) -
        θ*(9*f/32)*pairing (deviation c) linearWeight - P*energy (deviation c) ≤
      (3/16)*(∫ x in (0:ℝ)..L, max (frozenD f u v x) 0) + E-binDeduction P d E := by
  intro u P E
  let activeSet := active c f u v
  let g := centeredWeight activeSet θ
  have hp := active_measurable hc f u v
  have hg : Continuous g := (residual_cont hp θ).sub continuous_const
  have ha : IntervalIntegrable (deviation c) volume 0 L := intervalIntegrable_const.sub hc
  have haa := Head.interval_sq_of_bound (by norm_num : (0:ℝ) ≤ L) ha (C := |u|+4) (by
    intro x hx
    change |u - c x| ≤ _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by linarith [(hcunit x hx).1] : 0 ≤ c x)]
                                  linarith [(hcunit x hx).2]))
  have h := head_covariance_bin (c := c) (g := g) (B := B) hf hB haa
    ((hg.pow 2).intervalIntegrable 0 L) (ha.mul_continuousOn hg.continuousOn) hd hdI
    (E₀ := E₀) (by
      change 135*f*variance (residual activeSet θ)/1024 ≤ E₀
      linarith only [hW])
  have hpos := positive_head hc f v
  have hs := covariance_split hc hp θ
  change pairing (deviation c) g = pairing (deviation c) (weight activeSet) -
    θ*pairing (deviation c) linearWeight at hs
  rw [hs] at h
  change 9*f/32*_ - P*energy (deviation c) ≤ E-binDeduction P d E at h
  change (∫ x in (0:ℝ)..L, max (switchValue c f u v x) 0) ≤
    (∫ x in (0:ℝ)..L, max (frozenD f u v x) 0) +
    (3*f/2)*pairing (deviation c) (weight activeSet) at hpos
  linarith only [h, hpos]

end Feedback.HeadEnvelope
