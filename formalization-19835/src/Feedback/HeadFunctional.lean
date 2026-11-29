import Feedback.HeadSupportFTC
import Feedback.HeadCentering
import Feedback.HeadReduction
import Feedback.HeadTrapezoid

/-! The Step 5 and Step 6 estimates for the complete reference head, including
the signed affine terms and the actual quadratic moment. -/
noncomputable section
namespace Feedback.HeadEnvelope
open MeasureTheory Set

def coefficientOne (f x : ℝ) := (3*f/4)*(1/2-3*x/2)

def headFunctional (c : ℝ → ℝ) (f θ B z u v : ℝ) :=
  (∫ x in (0:ℝ)..L, c x*Support.reference (headRow f x) (headCol c f u v x))
    -(∫ x in (0:ℝ)..L, coefficientOne f x*(c x-z)) -(f*u+v)/8
    + θ*(9*f/32)*(∫ x in (0:ℝ)..L, (1/3-x)*(c x-z))
    - (3*f/4*(1/5-B))*(∫ x in (0:ℝ)..L, c x^2)

def headBoundary (f u v : ℝ) :=
  (3*(v+f*u)^2+(max (v+f*u-2*f) 0)^2-4*(max (v-f*u) 0)^2)/(64*f)

theorem full_head {c : ℝ → ℝ} {f θ B E₀ d u v : ℝ} (z : ℝ)
    (hc : IntervalIntegrable c volume 0 L)
    (hr : ∀ x ∈ Icc 0 L, c x ∈ Icc (1/4) 4)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : headMean c = u)
    (hf : 0 < f) (hB : B < 1/5) (hd : 0 ≤ d) (hdI : d ≤ energy (deviation c))
    (hW : (135*f/1024)*HeadWeight.variance
      (HeadWeight.residual (HeadWeight.active c f u v) θ) ≤ E₀) :
    let P := 3*f/4*(1/5-B)
    let E := E₀/(1-5*B)
    headFunctional c f θ B z u v ≤
      (f*u-v)/8 + headBoundary f u v +
      HeadTrapezoid.rule ((v+f*u-2*f)/2) ((v-f*u)/2) -
      (1/5-B)*f*u^2/2 + E-binDeduction P d E := by
  intro P E
  have hmean : (∫ x in (0:ℝ)..L, c x) = L*u := by rw [← length_times_mean,hm]
  have href := head_reference_integral hc hf hu hv hmean
  have hlinear := head_linear_term hc f u v z hm
  have hrow : Continuous (headRow f) := by unfold headRow; fun_prop
  have hco : Continuous (coefficientOne f) := by unfold coefficientOne; fun_prop
  change (∫ x in (0:ℝ)..L, c x*headRow f x-coefficientOne f x*(c x-z)) -
    (f*u+v)/8 = (f*u-v)/8 at hlinear
  rw [intervalIntegral.integral_sub (g := fun x => coefficientOne f x*(c x-z))
    (hc.mul_continuousOn hrow.continuousOn)
    ((hc.sub intervalIntegrable_const).continuousOn_mul hco.continuousOn)] at hlinear
  have htilt := tilt_center z hc
  have hs := switched_head_bin (f := f) (v := v) (θ := θ) hc hr hf.le hB hd hdI
    (by simpa only [hm] using hW)
  simp only [hm] at hs
  have htrap := HeadTrapezoid.frozen_integral f u v
  have h₂ := Head.interval_sq_of_bound (by norm_num : (0:ℝ) ≤ L) hc (C := 4)
    (fun x hx => by rw [abs_of_nonneg (by linarith [(hr x hx).1] : 0 ≤ c x)]; exact (hr x hx).2)
  have hsecond := second_raw_eq hc h₂
  rw [hm] at hsecond
  have hD : (∫ x in (0:ℝ)..L, max (excessD c f u v x) 0) =
      ∫ x in (0:ℝ)..L, max (HeadWeight.switchValue c f u v x) 0 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x ∈ Icc 0 L := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤L)] using hx
    change max (excessD c f u v x) 0 = max (HeadWeight.switchValue c f u v x) 0
    rw [excessD, HeadWeight.switchValue, min_eq_left hx'.2, max_eq_right hx'.1,
      intervalIntegral.integral_sub (hc.mono_set (uIcc_subset_uIcc_left hx)) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    ring
  rw [hD] at href
  unfold headFunctional
  rw [href,htilt,hsecond]
  change _ ≤ (f*u-v)/8+headBoundary f u v+_ - (1/5-B)*f*u^2/2+E-binDeduction P d E
  dsimp [P, E, headBoundary, linearWeight, frozenD, headRow, coefficientOne, L] at *
  rw [show linearWeight = (fun x : ℝ => 1/3-x) from rfl] at hs
  linarith only [hs, htrap, hlinear]

end Feedback.HeadEnvelope
