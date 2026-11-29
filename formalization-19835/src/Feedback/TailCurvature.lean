import Feedback35.TailRangeCore
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic

/-! The tail variance deduction for the long clock. The quadratic spline is
given by its published rational coefficients. On each consecutive closed
spline cell the derivative is a quadratic polynomial. Comparing its secants
controls both one-sided values at every join. -/

noncomputable section
namespace Feedback.TailCurvature
open Set MeasureTheory Filter
open scoped Topology

def B : ℝ := 135415157559/75611318110000
def gamma : ℝ := 114999/1000000

private def hinge (k t : ℝ) : ℝ := (max (t-k) 0)^2
private def hingeSlope (k t : ℝ) : ℝ := 2 * max (t-k) 0

/-- Q with the shifted constant used for the final target. -/
def potential (t : ℝ) : ℝ :=
  0.0151255 + 0.0162354*(t-1)
    - 0.0116521*(hinge (3/4) t - hinge (5/4) t)
    - 0.002913*(hinge 1 t - hinge (3/2) t)
    - 0.0156244*(hinge (5/4) t - hinge (7/4) t)

private def qSlope (t : ℝ) : ℝ :=
  0.0162354
    - 0.0116521*(hingeSlope (3/4) t - hingeSlope (5/4) t)
    - 0.002913*(hingeSlope 1 t - hingeSlope (3/2) t)
    - 0.0156244*(hingeSlope (5/4) t - hingeSlope (7/4) t)

/-- The concrete tail function before the variance deduction. -/
def phi (z t : ℝ) : ℝ :=
  -(1/5-B)*t^2 - (1/4 - t/40 + 2*potential t)*(z-t)

private def adjusted (z t : ℝ) : ℝ := phi z t + gamma*t^2

private def slope (z t : ℝ) : ℝ :=
  -2*(1/5-B)*t - (-1/40 + 2*qSlope t)*(z-t) +
    (1/4 - t/40 + 2*potential t) + 2*gamma*t

private theorem hinge_deriv (k t : ℝ) :
    HasDerivAt (hinge k) (hingeSlope k t) t := by
  have hpow (x : ℝ) : HasDerivAt (fun y : ℝ => (y-k)^2) (2*(x-k)) x := by
    convert (((hasDerivAt_id x).sub_const k).pow 2) using 1 <;> first | rfl | dsimp; ring
  rcases lt_trichotomy t k with h | rfl | h
  · rw [hingeSlope, max_eq_right (sub_nonpos.mpr h.le), mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    simp [hinge, max_eq_right (sub_nonpos.mpr hx.le)]
  · have hl : HasDerivWithinAt (hinge t) 0 (Iic t) t := by
      apply (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
      · exact fun x hx => by simp [hinge, max_eq_right (sub_nonpos.mpr (mem_Iic.mp hx))]
      · simp [hinge]
    have hr : HasDerivWithinAt (hinge t) 0 (Ici t) t := by
      have hh := (hpow t).hasDerivWithinAt (s := Ici t)
      simp only [sub_self, mul_zero] at hh
      apply hh.congr
      · exact fun x hx => by simp [hinge, max_eq_left (sub_nonneg.mpr (mem_Ici.mp hx))]
      · simp [hinge]
    simpa [hingeSlope, Iic_union_Ici] using hl.union hr
  · rw [hingeSlope, max_eq_left (sub_nonneg.mpr h.le)]
    apply (hpow t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    simp [hinge, max_eq_left (sub_nonneg.mpr hx.le)]

private theorem q_deriv (t : ℝ) : HasDerivAt potential (qSlope t) t := by
  have h := ((((hasDerivAt_id t).sub_const 1).const_mul 0.0162354).const_add 0.0151255).sub
    (((hinge_deriv (3/4) t).sub (hinge_deriv (5/4) t)).const_mul 0.0116521)
  have h' := (h.sub (((hinge_deriv 1 t).sub (hinge_deriv (3/2) t)).const_mul 0.002913)).sub
    (((hinge_deriv (5/4) t).sub (hinge_deriv (7/4) t)).const_mul 0.0156244)
  convert h' using 1 <;> first | rfl | simp only [qSlope, mul_one]

private theorem adjusted_deriv (z t : ℝ) : HasDerivAt (adjusted z) (slope z t) t := by
  have hp := (hasDerivAt_id t).pow 2
  have hchi := ((hasDerivAt_const t (1/4:ℝ)).sub ((hasDerivAt_id t).div_const 40)).add
    ((q_deriv t).const_mul 2)
  have h := ((hp.const_mul (-(1/5-B))).sub
    (hchi.mul ((hasDerivAt_const t z).sub (hasDerivAt_id t)))).add (hp.const_mul gamma)
  convert h using 1 <;> first | rfl | unfold slope; dsimp; ring

private theorem anti_glue {g : ℝ → ℝ} {l b r : ℝ}
    (hl : l ≤ b) (hr : b ≤ r)
    (left : AntitoneOn g (Icc l b)) (right : AntitoneOn g (Icc b r)) :
    AntitoneOn g (Icc l r) := by
  intro x hx y hy hxy
  by_cases h : y ≤ b
  · exact left ⟨hx.1, hxy.trans h⟩ ⟨hy.1, h⟩ hxy
  by_cases h' : b ≤ x
  · exact right ⟨h', hx.2⟩ ⟨h'.trans hxy, hy.2⟩ hxy
  exact (right ⟨le_rfl, hr⟩ ⟨le_of_not_ge h, hy.2⟩ (le_of_not_ge h)).trans
    (left ⟨hx.1, le_of_not_ge h'⟩ ⟨hl, le_rfl⟩ (le_of_not_ge h'))


private def polySlope (c₀ c₁ c₂ z t : ℝ) : ℝ :=
  -2*(1/5-B)*t - (-1/40 + 2*(c₁+2*c₂*t))*(z-t) +
    (1/4-t/40+2*(c₀+c₁*t+c₂*t^2)) + 2*gamma*t

/-- A secant of the adjusted derivative on one cell has slope equal to the
adjusted curvature at its midpoint. This includes one-sided endpoint values. -/
private theorem poly_anti {l r c₀ c₁ c₂ z : ℝ}
    (cell : EqOn (slope z) (polySlope c₀ c₁ c₂ z) (Icc l r))
    (bound : ∀ t ∈ Icc l r,
      -2*(1/5-B)-1/20+4*c₁+12*c₂*t-4*c₂*z+2*gamma ≤ 0) :
    AntitoneOn (slope z) (Icc l r) := by
  intro x hx y hy hxy
  rw [cell hx, cell hy]
  have hmid : (x+y)/2 ∈ Icc l r := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (bound _ hmid)
  unfold polySlope
  linarith only [h]

private theorem adjusted_antitone {z : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4) :
    AntitoneOn (slope z) (Icc (1/4) 4) := by
  obtain ⟨hz₀, hz₁⟩ := hz
  have cell0 : AntitoneOn (slope z) (Icc (1/4) (3/4)) := by
    apply poly_anti (c₀ := -11099/10000000) (c₁ := 81177/5000000) (c₂ := 0)
    · rintro t ⟨ht₀, ht₁⟩
      unfold slope polySlope qSlope potential hinge hingeSlope
      rw [max_eq_right (show t-(3/4) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(1) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(5/4) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(3/2) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(7/4) ≤ 0 by linarith only [ht₁])]
      ring
    · rintro t ⟨ht₀, ht₁⟩
      unfold B gamma
      linarith only [ht₀, ht₁, hz₀, hz₁]
  have cell1 : AntitoneOn (slope z) (Icc (3/4) (1)) := by
    apply poly_anti (c₀ := -1226273/160000000) (c₁ := 674271/20000000) (c₂ := -116521/10000000)
    · rintro t ⟨ht₀, ht₁⟩
      unfold slope polySlope qSlope potential hinge hingeSlope
      rw [max_eq_left (show 0 ≤ t-(3/4) by linarith only [ht₀]),
        max_eq_right (show t-(1) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(5/4) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(3/2) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(7/4) ≤ 0 by linarith only [ht₁])]
      ring
    · rintro t ⟨ht₀, ht₁⟩
      unfold B gamma
      linarith only [ht₀, ht₁, hz₀, hz₁]
  have cell2 : AntitoneOn (slope z) (Icc (1) (5/4)) := by
    apply poly_anti (c₀ := -1692353/160000000) (c₁ := 790791/20000000) (c₂ := -145651/10000000)
    · rintro t ⟨ht₀, ht₁⟩
      unfold slope polySlope qSlope potential hinge hingeSlope
      rw [max_eq_left (show 0 ≤ t-(3/4) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(1) by linarith only [ht₀]),
        max_eq_right (show t-(5/4) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(3/2) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(7/4) ≤ 0 by linarith only [ht₁])]
      ring
    · rintro t ⟨ht₀, ht₁⟩
      unfold B gamma
      linarith only [ht₀, ht₁, hz₀, hz₁]
  have cell3 : AntitoneOn (slope z) (Icc (5/4) (3/2)) := by
    apply poly_anti (c₀ := -671357/40000000) (c₁ := 494703/10000000) (c₂ := -92687/5000000)
    · rintro t ⟨ht₀, ht₁⟩
      unfold slope polySlope qSlope potential hinge hingeSlope
      rw [max_eq_left (show 0 ≤ t-(3/4) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(1) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(5/4) by linarith only [ht₀]),
        max_eq_right (show t-(3/2) ≤ 0 by linarith only [ht₁]),
        max_eq_right (show t-(7/4) ≤ 0 by linarith only [ht₁])]
      ring
    · rintro t ⟨ht₀, ht₁⟩
      unfold B gamma
      linarith only [ht₀, ht₁, hz₀, hz₁]
  have cell4 : AntitoneOn (slope z) (Icc (3/2) (7/4)) := by
    apply poly_anti (c₀ := -409187/40000000) (c₁ := 407313/10000000) (c₂ := -39061/2500000)
    · rintro t ⟨ht₀, ht₁⟩
      unfold slope polySlope qSlope potential hinge hingeSlope
      rw [max_eq_left (show 0 ≤ t-(3/4) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(1) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(5/4) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(3/2) by linarith only [ht₀]),
        max_eq_right (show t-(7/4) ≤ 0 by linarith only [ht₁])]
      ring
    · rintro t ⟨ht₀, ht₁⟩
      unfold B gamma
      linarith only [ht₀, ht₁, hz₀, hz₁]
  have cell5 : AntitoneOn (slope z) (Icc (7/4) (4)) := by
    apply poly_anti (c₀ := 752401/20000000) (c₁ := -139541/10000000) (c₂ := 0)
    · rintro t ⟨ht₀, ht₁⟩
      unfold slope polySlope qSlope potential hinge hingeSlope
      rw [max_eq_left (show 0 ≤ t-(3/4) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(1) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(5/4) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(3/2) by linarith only [ht₀]),
        max_eq_left (show 0 ≤ t-(7/4) by linarith only [ht₀])]
      ring
    · rintro t ⟨ht₀, ht₁⟩
      unfold B gamma
      linarith only [ht₀, ht₁, hz₀, hz₁]
  exact anti_glue (by norm_num) (by norm_num)
    (anti_glue (by norm_num) (by norm_num)
      (anti_glue (by norm_num) (by norm_num)
        (anti_glue (by norm_num) (by norm_num)
          (anti_glue (by norm_num) (by norm_num) cell0 cell1) cell2) cell3) cell4) cell5

/-- The published gamma for the entire spline including every join. -/
theorem adjusted_concave {z : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4) :
    ConcaveOn ℝ (Icc (1/4) 4) (fun t => phi z t + gamma*t^2) := by
  have hd : Differentiable ℝ (adjusted z) := fun t => (adjusted_deriv z t).differentiableAt
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
  intro x hx y hy hxy
  rw [(adjusted_deriv z x).deriv, (adjusted_deriv z y).deriv]
  exact adjusted_antitone hz (interior_subset hx) (interior_subset hy) hxy

private theorem integrable_compact_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {c : α → ℝ} {g : ℝ → ℝ}
    (hc : AEMeasurable c μ) (hrange : ∀ᵐ x ∂μ, c x ∈ Icc (1/4:ℝ) 4)
    (hg : Continuous g) : Integrable (fun x => g (c x)) μ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (1/4:ℝ) 4) (f := fun t => ‖g t‖) hg.norm.continuousOn
  apply (integrable_const M).mono' (hg.measurable.comp_aemeasurable hc).aestronglyMeasurable
  filter_upwards [hrange] with x hx
  exact hM (mem_image_of_mem _ hx)

/-- Strong Jensen for the same tail profile that supplies the mean and variance.
The probability measure may be the normalized tail density on scale coordinates,
or its pushforward to unit coordinates. -/
theorem variance_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {c : α → ℝ} {z : ℝ}
    (hz : z ∈ Icc (1/4:ℝ) 4) (hc : AEMeasurable c μ)
    (hrange : ∀ᵐ x ∂μ, c x ∈ Icc (1/4:ℝ) 4) :
    let v := ∫ x, c x ∂μ
    (∫ x, phi z (c x) ∂μ)/2 ≤ phi z v/2 - gamma/2*(∫ x, (c x-v)^2 ∂μ) := by
  intro v
  have hphi : Continuous (phi z) := by unfold phi potential hinge; fun_prop
  have hadj : Continuous (adjusted z) := continuous_iff_continuousAt.mpr
    (fun t => (adjusted_deriv z t).continuousAt)
  have hi : Integrable c μ := integrable_compact_range (g := id) hc hrange continuous_id
  have hi₂ := integrable_compact_range (g := fun t => t^2) hc hrange (by fun_prop)
  have hip := integrable_compact_range hc hrange hphi
  have hj := (adjusted_concave hz).le_map_integral (f := c) hadj.continuousOn
    isClosed_Icc hrange hi (integrable_compact_range hc hrange hadj)
  change (∫ x, phi z (c x) + gamma*(c x)^2 ∂μ) ≤ phi z v + gamma*v^2 at hj
  rw [integral_add hip (hi₂.const_mul _), integral_const_mul] at hj
  have hvar : (∫ x, (c x-v)^2 ∂μ) = (∫ x, (c x)^2 ∂μ)-v^2 := by
    have e : (fun x => (c x-v)^2) = fun x => (c x)^2 - (2*v)*c x + v^2 := by funext x; ring
    have hs : Integrable (fun x => (c x)^2 - (2*v)*c x) μ := hi₂.sub (hi.const_mul _)
    rw [e, integral_add hs (integrable_const (v^2)),
      integral_sub hi₂ (hi.const_mul (2*v)), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change (∫ x, (c x)^2 ∂μ) - 2*v*v + v^2 = _
    ring
  rw [hvar]
  linarith only [hj]

/-- Appendix C.5 on one unit-coordinate tail: the prefix gain and both
Jensen terms are computed on the identical profile, for every cutoff. -/
theorem prefix_reduction {c : ℝ → ℝ} {u z p : ℝ}
    (hz : z ∈ Icc (1/4:ℝ) 4) (hu : u ∈ Icc (1/4:ℝ) 4)
    (hp : p ∈ Icc 0 1) (hc : Measurable c)
    (hrange : ∀ x ∈ Icc (0:ℝ) 1, c x ∈ Icc (1/4:ℝ) 4) :
    let v := ∫ x in (0:ℝ)..1, c x
    let d := max (v-u) 0
    let w := d/(4*v)
    ((u + ∫ x in (0:ℝ)..p, (((1+x)⁻¹)^2)*c x) * (v - ∫ x in (0:ℝ)..p, c x) - u*v)/4 +
      (∫ x in (0:ℝ)..1, phi z (c x))/2 ≤
      phi z v/2 + d^2*((1+w)^2+(1-4*w)*(1+tailK w gamma))/(64*tailDen w (tailK w gamma)) := by
  intro v d w
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr (by
    simp [μ, Real.volume_Ioc])
  have ha : ∀ᵐ x ∂μ, c x ∈ Icc (1/4:ℝ) 4 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    exact hrange _ ⟨hx.1.le, hx.2⟩
  have hv : (∫ x, c x ∂μ) = v := (intervalIntegral.integral_of_le zero_le_one).symm
  have hi : Integrable c μ := integrable_compact_range (g := id) hc.aemeasurable ha continuous_id
  have hvi : 1/4 ≤ v := by
    have h := integral_mono_ae (integrable_const (1/4:ℝ)) hi (ha.mono fun _ hx => hx.1)
    simpa [hv] using h
  have hv₀ : 0 < v := by linarith only [hvi]
  have hu₀ : 0 ≤ u := by linarith only [hu.1]
  have hj := variance_jensen hz hc.aemeasurable ha
  change (∫ x, phi z (c x) ∂μ)/2 ≤
    phi z (∫ x, c x ∂μ)/2-gamma/2*(∫ x, (c x-(∫ x, c x ∂μ))^2 ∂μ) at hj
  rw [hv] at hj
  have hj' : (∫ x in (0:ℝ)..1, phi z (c x))/2 ≤
      phi z v/2 - gamma/2*(∫ x in (0:ℝ)..1, (c x-v)^2) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hj
  have hci := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have hvar := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (integrable_compact_range (g := fun t => (t-v)^2) hc.aemeasurable ha (by fun_prop))
  have hc₀ : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ c x := by
    intro t ht
    linarith only [(hrange t ht).1]
  have hobj : tailObjective c u v gamma p ≤
      d^2*((1+w)^2+(1-4*w)*(1+tailK w gamma))/(64*tailDen w (tailK w gamma)) := by
    by_cases huv : u ≤ v
    · simpa only [d, w, max_eq_left (sub_nonneg.mpr huv)] using
        Feedback35.Tail.tailObjective_joint hp.1 hp.2 (show 5/48 < gamma by norm_num [gamma])
          hu₀ huv hv₀ hci hvar hc₀ (rfl : (∫ x in (0:ℝ)..1, c x) = v)
    · have hvu := le_of_not_ge huv
      simpa [d, w, max_eq_right (sub_nonpos.mpr hvu)] using
        tailObjective_nonpos hp.1 hp.2 (show 0 ≤ gamma by norm_num [gamma]) hvu
          hci hc₀ (rfl : (∫ x in (0:ℝ)..1, c x) = v)
  unfold tailObjective at hobj
  linarith only [hobj, hj']

end Feedback.TailCurvature







