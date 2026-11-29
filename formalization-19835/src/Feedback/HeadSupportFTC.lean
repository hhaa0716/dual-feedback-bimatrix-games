import Feedback.HeadPrimitive
import Feedback.Support
import Feedback.HeadEnvelope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact FTC elimination of the reference support on the head (Step 5). -/
noncomputable section
namespace Feedback.HeadEnvelope
open MeasureTheory Set

def headRow (f x : ℝ) := 3*f/4-9*f/8*x
def headCol (c : ℝ → ℝ) (f u v x : ℝ) :=
  3*(v+f*u)/8-(9*f/8)*(∫ y in (0:ℝ)..x, c y)
def excessD (c : ℝ → ℝ) (f u v x : ℝ) :=
  (v+f*u-2*f)/2-(3*f/2)*(∫ y in (0:ℝ)..x, c y-1)

private theorem decompose {a t D : ℝ} (ha : 0 ≤ a) (he : t-a=3*D/4) :
    Support.reference a t = a+(3/4)*max t 0+(3/16)*max D 0 := by
  unfold Support.reference
  rw [max_eq_left ha]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, min_eq_right ha, max_eq_right (by linarith : D ≤ 0)]
    ring
  · rw [max_eq_left ht]
    rcases le_total t a with h | h
    · rw [min_eq_right h, max_eq_right (by linarith : D ≤ 0)]
      ring
    · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ D)]
      linarith

/-- Exact boundary terms left by the two positive parts. All three support
terms and the switching function are computed from the same bounded head. -/
theorem head_reference_integral {c : ℝ → ℝ} {f u v : ℝ}
    (hc : IntervalIntegrable c volume 0 L) (hf : 0 < f)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : (∫ x in (0:ℝ)..L, c x) = L*u) :
    (∫ x in (0:ℝ)..L, c x*Support.reference (headRow f x) (headCol c f u v x)) =
      (∫ x in (0:ℝ)..L, c x*headRow f x) +
      (3/16)*(∫ x in (0:ℝ)..L, max (excessD c f u v x) 0) +
      (3*(v+f*u)^2+(max (v+f*u-2*f) 0)^2-4*(max (v-f*u) 0)^2)/(64*f) := by
  let t := headCol c f u v
  let D := excessD c f u v
  let a := headRow f
  have hi : IntervalIntegrable (fun x => c x-1) volume 0 L := hc.sub intervalIntegrable_const
  have ha : Continuous a := by unfold a headRow; fun_prop
  have ht : ContinuousOn t (uIcc 0 L) :=
    continuousOn_const.sub (continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc))
  have hD : ContinuousOn D (uIcc 0 L) :=
    continuousOn_const.sub (continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc))
  have htp := ht.sup (continuousOn_const (c := (0:ℝ)))
  have hDp := hD.sup (continuousOn_const (c := (0:ℝ)))
  have it := hc.mul_continuousOn htp
  have iD := hi.mul_continuousOn hDp
  have ia := hc.mul_continuousOn ha.continuousOn
  have intc (x : ℝ) (hx : x ∈ uIcc 0 L) :
      (∫ y in (0:ℝ)..x, c y-1) = (∫ y in (0:ℝ)..x, c y)-x := by
    rw [intervalIntegral.integral_sub (hc.mono_set (uIcc_subset_uIcc_left hx))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have int0 := Head.integral_positive_coefficient (D := 3*(v+f*u)/8)
    (H := 9*f/8) hc (by positivity) (by positivity)
  have int1 := Head.integral_positive_coefficient_any_start
    (D := (v+f*u-2*f)/2) (H := 3*f/2) hi (by positivity)
  change (∫ x in (0:ℝ)..L, c x*max (t x) 0) = _ at int0
  change (∫ x in (0:ℝ)..L, (c x-1)*max (D x) 0) = _ at int1
  rw [intc L right_mem_uIcc, hm] at int1
  rw [hm] at int0
  have heq : (∫ x in (0:ℝ)..L, c x*Support.reference (a x) (t x)) =
      ∫ x in (0:ℝ)..L, (c x*a x+(3/4)*(c x*max (t x) 0)) +
        ((3/16)*max (D x) 0+(3/16)*((c x-1)*max (D x) 0)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ≤ L := (uIcc_of_le (by norm_num : (0:ℝ) ≤ L) ▸ hx).2
    have hax : 0 ≤ a x := by
      change 0 ≤ 3*f/4-9*f/8*x
      unfold L at hx'
      nlinarith only [mul_nonneg hf.le (sub_nonneg.mpr hx')]
    dsimp only
    rw [decompose (t := t x) (D := D x) hax (by
      dsimp [a, t, D, headCol, headRow, excessD]
      rw [intc x hx]
      ring)]
    ring
  rw [intervalIntegral.integral_add (ia.add (it.const_mul _))
      ((hDp.intervalIntegrable.const_mul _).add (iD.const_mul _)),
    intervalIntegral.integral_add ia (it.const_mul _),
    intervalIntegral.integral_add (hDp.intervalIntegrable.const_mul _) (iD.const_mul _),
    intervalIntegral.integral_const_mul (3/4:ℝ),
    intervalIntegral.integral_const_mul (3/16:ℝ),
    intervalIntegral.integral_const_mul (3/16:ℝ), int0, int1] at heq
  change (∫ x in (0:ℝ)..L, c x*Support.reference (a x) (t x)) = _
  rw [heq]
  change _ = (∫ x in (0:ℝ)..L, c x*a x) +
    (3/16)*(∫ x in (0:ℝ)..L, max (D x) 0) + _
  unfold L
  rw [show 3*(v+f*u)/8-9*f/8*(2/3*u) = (v-f*u)*(3/8) by ring,
    show (v+f*u-2*f)/2-3*f/2*(2/3*u-2/3) = (v-f*u)*(1/2) by ring,
    show (v+f*u-2*f)/2 = (v+f*u-2*f)*(1/2) by ring]
  have pos_mul (x k : ℝ) (h : 0 ≤ k) : max (x*k) 0 = max x 0 * k := by
    rw [max_mul_of_nonneg _ _ h, zero_mul]
  rw [pos_mul _ (3/8) (by norm_num), pos_mul _ (1/2) (by norm_num),
    pos_mul _ (1/2) (by norm_num)]
  field_simp
  ring

end Feedback.HeadEnvelope
