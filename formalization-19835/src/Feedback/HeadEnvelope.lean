import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Head covariance, the hard variance cap and the variance-bin deduction.
The first two integrals below run over the *same* source profile. -/
noncomputable section
namespace Feedback.HeadEnvelope
open MeasureTheory Set

abbrev L : ℝ := 2/3

def energy (g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..L, (g x)^2
def pairing (a b : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..L, a x*b x

theorem energy_nonneg (g : ℝ → ℝ) : 0 ≤ energy g :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun x => sq_nonneg _)

/-- This argument also covers a zero-variance bin. -/
theorem pairing_sq_le {a b : ℝ → ℝ}
    (ha : IntervalIntegrable (fun x => (a x)^2) volume 0 L)
    (hb : IntervalIntegrable (fun x => (b x)^2) volume 0 L)
    (hab : IntervalIntegrable (fun x => a x*b x) volume 0 L) :
    (pairing a b)^2 ≤ energy a * energy b := by
  have h (k : ℝ) : 0 ≤ energy a*(k*k) + (2*pairing a b)*k + energy b := by
    have hpoint := energy_nonneg (fun x => k*a x+b x)
    unfold energy at hpoint
    have ex : (fun x => (k*a x+b x)^2) =
        fun x => (k*k)*(a x)^2+(2*k)*(a x*b x)+(b x)^2 := by funext x; ring
    rw [ex, intervalIntegral.integral_add ((ha.const_mul _).add (hab.const_mul _)) hb,
      intervalIntegral.integral_add (ha.const_mul _) (hab.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hpoint
    unfold energy pairing
    linarith only [hpoint]
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith only [hd]

def headMean (c : ℝ → ℝ) : ℝ := (3/2) * ∫ x in (0:ℝ)..L, c x
def deviation (c : ℝ → ℝ) (x : ℝ) : ℝ := headMean c-c x

/-- Fubini on the head triangle by integration by parts. The weights and
the source can have jumps at the observed scale cells. -/
theorem prefix_swap {a b : ℝ → ℝ}
    (ha : IntervalIntegrable a volume 0 L) (hb : IntervalIntegrable b volume 0 L) :
    (∫ x in (0:ℝ)..L, (∫ y in (0:ℝ)..x, a y)*b x) =
      ∫ x in (0:ℝ)..L, a x*(∫ y in x..L, b y) := by
  let F := fun x : ℝ => ∫ y in (0:ℝ)..x, a y
  let G := fun x : ℝ => ∫ y in L..x, b y
  have hF := ha.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hG := hb.absolutelyContinuousOnInterval_intervalIntegral (c := L) right_mem_uIcc
  have hfg := hF.integral_mul_deriv_eq_deriv_mul hG
  change (∫ x in (0:ℝ)..L, F x*deriv G x) =
    F L*G L-F 0*G 0-∫ x in (0:ℝ)..L, deriv F x*G x at hfg
  have hleft : (∫ x in (0:ℝ)..L, F x*b x) = ∫ x in (0:ℝ)..L, F x*deriv G x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hb.ae_hasDerivAt_integral] with x hx hm
    rw [show deriv G x = b x from (hx (uIoc_subset_uIcc hm) L right_mem_uIcc).deriv]
  have hright : (∫ x in (0:ℝ)..L, deriv F x*G x) =
      -(∫ x in (0:ℝ)..L, a x*(∫ y in x..L, b y)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha.ae_hasDerivAt_integral] with x hx hm
    rw [show deriv F x = a x from (hx (uIoc_subset_uIcc hm) 0 left_mem_uIcc).deriv]
    dsimp only [G]
    rw [intervalIntegral.integral_symm L x]
    ring
  change (∫ x in (0:ℝ)..L, F x*b x) = _
  rw [hleft, hfg, hright]
  simp [F, G]

theorem deviation_centered {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 L) :
    (∫ x in (0:ℝ)..L, deviation c x) = 0 := by
  unfold deviation headMean
  rw [intervalIntegral.integral_sub intervalIntegrable_const hc, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  unfold L
  ring

/-- Bounded payoffs cut off even the last, unbounded bin. -/
theorem variance_cap {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 L)
    (hcc : IntervalIntegrable (fun x => (deviation c x)^2) volume 0 L)
    (hbound : ∀ x ∈ Icc 0 L, c x ∈ Icc (1/4) 4) :
    energy (deviation c) ≤ L*(headMean c-1/4)*(4-headMean c) := by
  let u := headMean c
  let C := (u-1/4)*(4-u)
  let k := 17/4-2*u
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ)≤L)
    hcc (intervalIntegrable_const.sub ((intervalIntegrable_const.sub hc).const_mul k))
    (g := fun x => C - k*(u-c x)) (by
      intro x hx
      obtain ⟨hlo,hhi⟩ := hbound x hx
      change (u-c x)^2 ≤ C - k*(u-c x)
      dsimp [C, k]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)])
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((intervalIntegrable_const.sub hc).const_mul k), intervalIntegral.integral_const_mul k,
    intervalIntegral.integral_const C, sub_zero, smul_eq_mul] at hi
  change energy (deviation c) ≤ L*C-k*(∫ x in (0:ℝ)..L, deviation c x) at hi
  rw [deviation_centered hc] at hi
  calc
    energy (deviation c) ≤ L*C := by linarith only [hi]
    _ = _ := by dsimp [C, u]; ring

/-- The extra deduction in a closed variance bin, exactly as in Appendix B. -/
def binDeduction (P d E : ℝ) := (max (Real.sqrt (P*d)-Real.sqrt E) 0)^2

private theorem square_bin {I d P E G : ℝ}
    (hd : 0 ≤ d) (hdI : d ≤ I) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcross : G^2 ≤ 4*E*(P*I)) :
    G - P*I ≤ E-binDeduction P d E := by
  let x := Real.sqrt (P*I)
  let y := Real.sqrt E
  let a := Real.sqrt (P*d)
  have hx : x^2 = P*I := Real.sq_sqrt (mul_nonneg hP (hd.trans hdI))
  have hy : y^2 = E := Real.sq_sqrt hE
  have hxy : 0 ≤ 2*x*y := by dsimp [x, y]; positivity
  have hG : G ≤ 2*x*y := by
    refine (le_abs_self G).trans ((sq_le_sq₀ (abs_nonneg _) hxy).mp ?_)
    rw [sq_abs, mul_pow, mul_pow, hx, hy]
    linarith only [hcross]
  have ha : a ≤ x := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdI hP)
  change G-P*I ≤ E-(max (a-y) 0)^2
  by_cases h : a ≤ y
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith only [hG, hx, hy, sq_nonneg (x-y)]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    have hs := (sq_le_sq₀ (by linarith : 0 ≤ a-y) (by linarith : 0 ≤ x-y)).mpr
      (by linarith : a-y ≤ x-y)
    nlinarith only [hG, hx, hy, hs]

/-- Variance-bin comparison for the actual covariance of a head profile with
its residual weight. The hypotheses specify the box lower endpoint and the
available bound for the energy of the residual (before the clipping loss B). -/
theorem head_covariance_bin {c g : ℝ → ℝ} {f B E₀ d : ℝ}
    (hf : 0 ≤ f) (hB : B < 1/5)
    (ha : IntervalIntegrable (fun x => (deviation c x)^2) volume 0 L)
    (hb : IntervalIntegrable (fun x => (g x)^2) volume 0 L)
    (hab : IntervalIntegrable (fun x => deviation c x*g x) volume 0 L)
    (hd : 0 ≤ d) (hdI : d ≤ energy (deviation c))
    (hW : 135*f*energy g/1024 ≤ E₀) :
    let P := 3*f/4*(1/5-B)
    let E := E₀/(1-5*B)
    9*f/32*pairing (deviation c) g - P*energy (deviation c) ≤ E-binDeduction P d E := by
  intro P E
  have hI := energy_nonneg (deviation c)
  have hw := energy_nonneg g
  have h0 : 0 ≤ E₀ := (by positivity : 0 ≤ 135*f*energy g/1024).trans hW
  have hden : 0 < 1-5*B := by linarith
  have hP : 0 ≤ P := mul_nonneg (by positivity) (by linarith)
  have hE : 0 ≤ E := div_nonneg h0 hden.le
  apply square_bin hd hdI hP hE
  have hcs := pairing_sq_le ha hb hab
  have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (9*f/32))
  have h2 := mul_le_mul_of_nonneg_right hW (mul_nonneg hf hI)
  dsimp [E, P]
  rw [show 4*(E₀/(1-5*B))*(3*f/4*(1/5-B)*energy (deviation c)) =
      (3/5)*E₀*f*energy (deviation c) by field_simp]
  nlinarith only [h1, h2]

end Feedback.HeadEnvelope
