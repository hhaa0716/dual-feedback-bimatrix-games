import Feedback.PaperGate
import Feedback.TailChangeVar
import Feedback.TailProduct
import Feedback.TailSingleCross
import Feedback.TailCurvature

/-! Appendix C.5 in the original scale coordinate. All primitives below
use the physical profile, with its possible jumps at finite cell boundaries. -/
noncomputable section
namespace Feedback.TailCoordinates
open MeasureTheory Set

def mass (c : ℝ → ℝ) : ℝ := 2 * ∫ t in (2/3:ℝ)..1, paperTailDensity t*c t

def headPrefix (c : ℝ → ℝ) (u ξ : ℝ) : ℝ := 2*u/3 + ∫ t in (2/3:ℝ)..ξ, c t

def tailSuffix (c : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ t in ξ..1, paperTailDensity t*c t

def signedGain (c : ℝ → ℝ) (u ξ : ℝ) : ℝ :=
  tailSuffix c ξ - paperTailDensity ξ * headPrefix c u ξ

private theorem density_cont : ContinuousOn paperTailDensity (Icc (2/3:ℝ) 1) := by
  unfold paperTailDensity
  fun_prop (disch := intro t ht; have := ht.2; positivity [show 0 < 1-3*t/4 by linarith])

private theorem density_nonneg {x : ℝ} (hx : x ∈ Icc (2/3:ℝ) 1) : 0 ≤ paperTailDensity x :=
  (paperTailDensity_range ⟨le_trans (by norm_num) hx.1, hx.2⟩).1

private theorem density_mono : MonotoneOn paperTailDensity (Icc (2/3:ℝ) 1) := by
  intro x hx y hy hxy
  have hy' : 0 < 1-3*y/4 := by linarith [hy.2]
  have hxy' : 1-3*y/4 ≤ 1-3*x/4 := by linarith only [hxy]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy'.le hxy' 2) (by norm_num))

private theorem restrict_int {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (2/3) 1) {p q : ℝ}
    (hp : p ∈ Icc (2/3:ℝ) 1) (hq : q ∈ Icc (2/3:ℝ) 1) :
    IntervalIntegrable f volume p q := by
  apply hf.mono_set
  rw [uIcc_of_le (by norm_num : (2/3:ℝ) ≤ 1)]
  exact uIcc_subset_Icc hp hq

private theorem weighted_int {c : ℝ → ℝ} (hc : IntervalIntegrable c volume (2/3) 1) :
    IntervalIntegrable (fun t => paperTailDensity t*c t) volume (2/3) 1 :=
  hc.continuousOn_mul (by simpa [uIcc_of_le (by norm_num : (2/3:ℝ) ≤ 1)] using density_cont)

/-- The signed coefficient is continuous and nonincreasing on the physical tail.
The profile itself needs only integrability and nonnegativity. -/
theorem signedGain_order {c : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hc : IntervalIntegrable c volume (2/3) 1)
    (hc₀ : ∀ t ∈ Icc (2/3:ℝ) 1, 0 ≤ c t) :
    ContinuousOn (signedGain c u) (Icc (2/3:ℝ) 1) ∧
    AntitoneOn (signedGain c u) (Icc (2/3:ℝ) 1) := by
  have hab : (2/3:ℝ) ≤ 1 := by norm_num
  have ha : (2/3:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨le_rfl,hab⟩
  have hb : (1:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨hab,le_rfl⟩
  have hwc := weighted_int hc
  have hU := intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc
  have hV := intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff' (by finiteness)).mp hwc)
  rw [uIcc_of_le hab] at hU hV
  constructor
  · exact hV.sub (density_cont.mul (continuousOn_const.add hU))
  intro x hx y hy hxy
  have hpre := intervalIntegral.integral_add_adjacent_intervals
    (restrict_int hc ha hx) (restrict_int hc hx hy)
  have hsuf := intervalIntegral.integral_add_adjacent_intervals
    (restrict_int hwc hx hy) (restrict_int hwc hy hb)
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hxy
    (fun t ht => hc₀ t (Icc_subset_Icc hx.1 hy.2 ht))
  have hw := intervalIntegral.integral_nonneg (μ := volume) hxy (fun t ht => mul_nonneg
    (density_nonneg (Icc_subset_Icc hx.1 hy.2 ht)) (hc₀ t (Icc_subset_Icc hx.1 hy.2 ht)))
  have hV' : tailSuffix c y ≤ tailSuffix c x := by
    unfold tailSuffix
    linarith only [hsuf,hw]
  have hU' : headPrefix c u x ≤ headPrefix c u y := by
    unfold headPrefix
    linarith only [hpre,hnn]
  have hpx : 0 ≤ headPrefix c u x := by
    unfold headPrefix
    have h := intervalIntegral.integral_nonneg (μ := volume) hx.1
      (fun t ht => hc₀ t ⟨ht.1,ht.2.trans hx.2⟩)
    linarith only [h,hu]
  exact sub_le_sub hV' (mul_le_mul (density_mono hx hy hxy) hU' hpx (density_nonneg hy))

/-- The positive physical integral is the gain at a single maximizing
physical cutoff, even for profiles discontinuous at cell boundaries. -/
theorem positive_prefix {c : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hc : IntervalIntegrable c volume (2/3) 1)
    (hc₀ : ∀ t ∈ Icc (2/3:ℝ) 1, 0 ≤ c t) :
    ∃ p ∈ Icc (2/3:ℝ) 1,
      (∫ t in (2/3:ℝ)..1, c t * max (signedGain c u t) 0) =
        headPrefix c u p * tailSuffix c p - (2*u/3)*(mass c/2) ∧
      ∀ q ∈ Icc (2/3:ℝ) 1, (∫ t in (2/3:ℝ)..q, c t*signedGain c u t) ≤
        headPrefix c u p * tailSuffix c p - (2*u/3)*(mass c/2) := by
  have hab : (2/3:ℝ) ≤ 1 := by norm_num
  have ha : (2/3:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨le_rfl,hab⟩
  have hb : (1:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨hab,le_rfl⟩
  have hwc := weighted_int hc
  obtain ⟨hcont,hord⟩ := signedGain_order hu hc hc₀
  obtain ⟨p,hp,he,hmax⟩ := tail_single_cross hab hc hc₀ hcont hord
  have hsuffix (t : ℝ) (ht : t ∈ Icc (2/3:ℝ) 1) :
      mass c/2 - (∫ y in (2/3:ℝ)..t, paperTailDensity y*c y) = tailSuffix c t := by
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (restrict_int hwc ha ht) (restrict_int hwc ht hb)
    unfold mass tailSuffix
    linarith only [hs]
  have hprod := tailProduct_integral (U₀ := 2*u/3) (V₀ := mass c/2)
    (restrict_int hc ha hp) (restrict_int hwc ha hp)
  have eqp : (∫ t in (2/3:ℝ)..p, c t*signedGain c u t) =
      headPrefix c u p * tailSuffix c p - (2*u/3)*(mass c/2) := by
    dsimp only at hprod
    rw [hsuffix p hp] at hprod
    unfold headPrefix
    rw [← hprod]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp.1] at ht
    simp only [signedGain, headPrefix, hsuffix t ⟨ht.1,ht.2.trans hp.2⟩]
  exact ⟨p,hp,he.trans eqp,fun q hq => (hmax q hq).trans_eq eqp⟩

private theorem weighted_prefix (q : ℝ → ℝ) {p : ℝ} (hp : p ∈ Icc (2/3:ℝ) 1) :
    2*(∫ t in (2/3:ℝ)..p, paperTailDensity t*q t) =
      ∫ x in (0:ℝ)..TailChangeVar.toUnit p, q (TailChangeVar.ofUnit x) := by
  simpa only [mul_assoc, intervalIntegral.integral_const_mul] using
    TailChangeVar.weighted_prefix q hp

theorem mass_eq (c : ℝ → ℝ) :
    mass c = ∫ x in (0:ℝ)..1, c (TailChangeVar.ofUnit x) := by
  simpa only [mass, TailChangeVar.toUnit_one] using
    weighted_prefix c (p := 1) ⟨by norm_num,le_rfl⟩

/-- The actual positive gain, with the source coefficient 3/4, is exactly
the product gain of the transported profile at a unit-coordinate cutoff. -/
theorem physical_gain_prefix {c : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hc : IntervalIntegrable c volume (2/3) 1)
    (hc₀ : ∀ t ∈ Icc (2/3:ℝ) 1, 0 ≤ c t) :
    let C := fun x => c (TailChangeVar.ofUnit x)
    ∃ p ∈ Icc (0:ℝ) 1,
      3/4*(∫ t in (2/3:ℝ)..1, c t*max (signedGain c u t) 0) =
        ((u+(∫ x in (0:ℝ)..p, ((1+x)⁻¹)^2*C x))*
        (mass c-(∫ x in (0:ℝ)..p, C x))-u*mass c)/4 := by
  intro C
  obtain ⟨p,hp,he,_⟩ := positive_prefix hu hc hc₀
  refine ⟨TailChangeVar.toUnit p, TailChangeVar.toUnit_mem hp, ?_⟩
  have ha : (2/3:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have hb : (1:ℝ) ∈ Icc (2/3:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hwc := weighted_int hc
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (restrict_int hwc ha hp) (restrict_int hwc hp hb)
  have hw := weighted_prefix c hp
  have hsuf : tailSuffix c p = (mass c-(∫ x in (0:ℝ)..TailChangeVar.toUnit p, C x))/2 := by
    unfold tailSuffix mass
    dsimp only [C]
    linarith only [hs,hw]
  rw [he,hsuf]
  unfold headPrefix
  rw [TailChangeVar.unweighted_prefix c hp]
  dsimp only [C]
  ring

/-- The original-scale positive gain and centered variance, at the same
profile, form a member of the class used in the unit-scale supremum. -/
theorem physical_gain_mem {c : ℝ → ℝ} {u γ : ℝ} (hu : 0 ≤ u)
    (hc : IntervalIntegrable c volume (2/3) 1)
    (he : IntervalIntegrable (fun t => (c t-mass c)^2) volume (2/3) 1)
    (hnn : ∀ t ∈ Icc (2/3:ℝ) 1, 0 ≤ c t) :
    3/4*(∫ t in (2/3:ℝ)..1, c t*max (signedGain c u t) 0) -
      γ*(∫ t in (2/3:ℝ)..1, paperTailDensity t*(c t-mass c)^2) ∈
        tailGains u (mass c) γ := by
  obtain ⟨p,hp,hgain⟩ := physical_gain_prefix hu hc hnn
  refine ⟨fun x => c (TailChangeVar.ofUnit x), p, hp,
    TailChangeVar.integrable_pullback hc, TailChangeVar.integrable_pullback he,
    fun t ht => hnn _ (TailChangeVar.ofUnit_mem ht), (mass_eq c).symm, ?_⟩
  have hvar := weighted_prefix (fun t => (c t-mass c)^2) (p := 1) ⟨by norm_num,le_rfl⟩
  rw [TailChangeVar.toUnit_one] at hvar
  rw [hgain]
  unfold tailObjective
  rw [← hvar]
  ring

/-- Explicit physical gain–variance bound, with a free curvature parameter. -/
theorem physical_joint {c : ℝ → ℝ} {u γ : ℝ} (hu : 0 ≤ u) (hv : 0 < mass c)
    (hγ : 4/25 ≤ γ) (hc : IntervalIntegrable c volume (2/3) 1)
    (he : IntervalIntegrable (fun t => (c t-mass c)^2) volume (2/3) 1)
    (hnn : ∀ t ∈ Icc (2/3:ℝ) 1, 0 ≤ c t) :
    let v := mass c
    let d := max (v-u) 0
    let y := d/(4*v)
    3/4*(∫ t in (2/3:ℝ)..1, c t*max (signedGain c u t) 0) -
      γ*(∫ t in (2/3:ℝ)..1, paperTailDensity t*(c t-v)^2) ≤
        d^2*((1+y)^2+(1-4*y)*(1+tailK y γ))/(64*tailDen y (tailK y γ)) := by
  intro v d y
  have hbdd : BddAbove (tailGains u v γ) := by
    refine ⟨d^2*((1+y)^2+(1-4*y)*(1+tailK y γ))/(64*tailDen y (tailK y γ)), ?_⟩
    rintro J ⟨c',p,hp,hi,hv2,h0,hm,rfl⟩
    by_cases huv : u ≤ v
    · simpa only [y,d,max_eq_left (sub_nonneg.mpr huv)] using
        tailObjective_joint hp.1 hp.2 hγ hu huv hv hi hv2 h0 hm
    · have hvu : v ≤ u := (not_le.mp huv).le
      simpa [y,d,max_eq_right (sub_nonpos.mpr hvu)] using
        tailObjective_nonpos hp.1 hp.2 (show 0 ≤ γ by linarith) hvu hi h0 hm
  exact (le_csSup hbdd (physical_gain_mem hu hc he hnn)).trans (tailGains_sup_bound hu hv hγ)

/-- Original-scale tail reduction at the final clock parameters, including
the positive physical gain and the full potential on the same profile. -/
theorem physical_reduction {c : ℝ → ℝ} {u z : ℝ}
    (hz : z ∈ Icc (1/4:ℝ) 4) (hu : u ∈ Icc (1/4:ℝ) 4) (hc : Measurable c)
    (hr : ∀ t ∈ Icc (2/3:ℝ) 1, c t ∈ Icc (1/4:ℝ) 4) :
    let v := mass c
    let d := max (v-u) 0
    let y := d/(4*v)
    3/4*(∫ t in (2/3:ℝ)..1, c t*max (signedGain c u t) 0) +
      (∫ t in (2/3:ℝ)..1, paperTailDensity t*TailCurvature.phi z (c t)) ≤
        TailCurvature.phi z v/2 +
        d^2*((1+y)^2+(1-4*y)*(1+tailK y TailCurvature.gamma))/
          (64*tailDen y (tailK y TailCurvature.gamma)) := by
  intro v d y
  have hnn (t : ℝ) (ht : t ∈ Icc (2/3:ℝ) 1) : 0 ≤ c t := le_trans (by norm_num) (hr t ht).1
  have hci : IntervalIntegrable c volume (2/3) 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top hc.aestronglyMeasurable 4
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ⟨ht.1.le,ht.2⟩)]
    exact (hr t ⟨ht.1.le,ht.2⟩).2
  obtain ⟨p,hp,hgain⟩ := physical_gain_prefix (le_trans (by norm_num) hu.1) hci hnn
  have hj := TailCurvature.prefix_reduction hz hu hp (hc.comp TailChangeVar.measurable_ofUnit)
    (fun t ht => hr _ (TailChangeVar.ofUnit_mem ht))
  have hφ := weighted_prefix (fun t => TailCurvature.phi z (c t))
    (p := 1) ⟨by norm_num,le_rfl⟩
  rw [TailChangeVar.toUnit_one] at hφ
  dsimp only [Function.comp_apply] at hj
  rw [← mass_eq c] at hj
  rw [hgain]
  change _ ≤ TailCurvature.phi z (mass c)/2 + _
  linarith only [hj,hφ]

end Feedback.TailCoordinates
