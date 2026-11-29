import Feedback.HeadPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The head profile in Appendix B fixes the two support coefficients jointly.
The estimates below use the Lebesgue integral of that very profile. -/
noncomputable section
namespace Feedback.Head
open MeasureTheory Set
open scoped Interval

/-- On a finite interval the square of an integrable bounded function is integrable. -/
theorem interval_sq_of_bound {a b C : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hC : ∀ x ∈ Icc a b, |g x| ≤ C) :
    IntervalIntegrable (fun x => g x ^ 2) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
  simp only [pow_two]
  exact hg.1.bdd_mul hg.1.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2
    (ae_of_all _ (fun x hx => by simpa [Real.norm_eq_abs] using hC x ⟨hx.1.le, hx.2⟩)))

/-- Integral Cauchy–Schwarz with a constant second factor, including zero-length intervals. -/
private theorem int_sq_le_length {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b) :
    (∫ t in a..b, g t)^2 ≤ (b-a)*(∫ t in a..b, g t^2) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  let M := (∫ t in a..b, g t)/(b-a)
  have hz := intervalIntegral.integral_nonneg_of_forall h.le
    (fun t => sq_nonneg (g t - M)) (μ := volume)
  have he : (∫ t in a..b, (g t-M)^2) =
      (∫ t in a..b, g t^2) - (2*M)*(∫ t in a..b, g t) + (b-a)*M^2 := by
    calc
      _ = ∫ t in a..b, (g t^2 - (2*M)*g t) + M^2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul]
        simp
  rw [he] at hz
  have hM : M*(b-a) = ∫ t in a..b, g t := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
  nlinarith only [mul_nonneg hz (sub_nonneg.mpr h.le), hM,
    congrArg (fun q : ℝ => q^2) hM, congrArg (fun q : ℝ => q*(∫ t in a..b, g t)) hM]

/-- A centered prefix integral controls both the prefix and its complementary suffix.
The coefficient vanishes at either endpoint. -/
theorem centered_prefix_sq {g : ℝ → ℝ} {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L)
    (hg : IntervalIntegrable g volume 0 L)
    (hg2 : IntervalIntegrable (fun t => g t^2) volume 0 L)
    (hm : (∫ t in (0:ℝ)..L, g t) = 0) :
    (∫ t in (0:ℝ)..x, g t)^2 ≤ x*(1-x/L)*(∫ t in (0:ℝ)..L, g t^2) := by
  have hleft : [[(0:ℝ),x]] ⊆ [[(0:ℝ),L]] := by
    rw [uIcc_of_le hx.1, uIcc_of_le hL.le]
    exact Icc_subset_Icc le_rfl hx.2
  have hright : [[x,L]] ⊆ [[(0:ℝ),L]] := by
    rw [uIcc_of_le hx.2, uIcc_of_le hL.le]
    exact Icc_subset_Icc hx.1 le_rfl
  have hl := int_sq_le_length hx.1 (hg.mono_set hleft) (hg2.mono_set hleft)
  have hr := int_sq_le_length hx.2 (hg.mono_set hright) (hg2.mono_set hright)
  have had := intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set hleft) (hg.mono_set hright)
  rw [hm] at had
  have hc : (∫ t in x..L, g t) = -(∫ t in (0:ℝ)..x, g t) := by linarith
  rw [hc, neg_sq] at hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg2.mono_set hleft)
    (hg2.mono_set hright)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_right hr hx.1]

/-- Appendix B, equation (headcoupled), including its uniform endpoint-independent bound. -/
theorem headcoupled {c : ℝ → ℝ} {u v f x : ℝ} (hf : 0 ≤ f) (hu : 0 < u)
    (hx : x ∈ Icc 0 (2/3)) (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ t ∈ Icc 0 (2/3), c t ∈ Icc (1/4) 4)
    (hm : (∫ t in (0:ℝ)..(2/3), c t) = 2/3*u) :
    let I := ∫ t in (0:ℝ)..(2/3), (c t-u)^2
    let H := 9*f/8
    let a := 3*f/4-H*x
    let t := 3*(v+f*u)/8-H*(∫ y in (0:ℝ)..x, c y)
    let DL := 3*(v-f*u)/8
    |a-(t-DL)/u| ≤ H/u*Real.sqrt (x*(1-x/(2/3))*I) ∧
      H/u*Real.sqrt (x*(1-x/(2/3))*I) ≤ H/u*Real.sqrt (I/6) := by
  intro I H a t DL
  let g := fun y => c y-u
  have hg : IntervalIntegrable g volume 0 (2/3) := hc.sub intervalIntegrable_const
  have hg2 := interval_sq_of_bound (by norm_num : (0:ℝ) ≤ 2/3) hg
    (C := 4+|u|) (by
      intro y hy
      change |c y - u| ≤ _
      have hcy : |c y| ≤ 4 := abs_le.mpr ⟨by linarith [(hb y hy).1], (hb y hy).2⟩
      linarith only [abs_sub (c y) u, hcy])
  have hm0 : (∫ y in (0:ℝ)..(2/3), g y) = 0 := by
    dsimp [g]
    rw [intervalIntegral.integral_sub hc intervalIntegrable_const, hm]
    simp
  have hl : [[(0:ℝ),x]] ⊆ [[(0:ℝ),2/3]] := by
    rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num : (0:ℝ) ≤ 2/3)]
    exact Icc_subset_Icc le_rfl hx.2
  have idn : a-(t-DL)/u = H/u*(∫ y in (0:ℝ)..x, g y) := by
    dsimp [a,t,DL,H,g]
    rw [intervalIntegral.integral_sub (hc.mono_set hl) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
    ring
  rw [idn, abs_mul, abs_of_nonneg (show 0 ≤ H/u by dsimp [H]; positivity)]
  have hs := centered_prefix_sq (by norm_num : (0:ℝ) < 2/3) hx hg hg2 hm0
  have hi : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun y => sq_nonneg (c y-u))
  have hsmall : x*(1-x/(2/3)) ≤ 1/6 := by nlinarith [sq_nonneg (x-1/3)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by dsimp [H]; positivity)
    exact (Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hs))
  · apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by dsimp [H]; positivity)
    linarith only [mul_le_mul_of_nonneg_right hsmall hi]


/-- The centered linear weight on the actual head has squared integral 2/81. -/
private theorem linear_weight_square :
    (∫ x in (0:ℝ)..(2/3), (x-1/3)^2) = 2/81 := by
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 (2/3) := continuous_id.intervalIntegrable
    (μ := volume) 0 (2/3)
  have hi2 : IntervalIntegrable (fun x : ℝ => x^2) volume 0 (2/3) := (continuous_id.pow 2).intervalIntegrable 0 (2/3)
  calc
    _ = ∫ x in (0:ℝ)..(2/3), (x^2 - (2/3)*x) + 1/9 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hi2.sub
        (hi.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hi2
        (hi.const_mul _), intervalIntegral.integral_const_mul, integral_pow, integral_id,
        intervalIntegral.integral_const]
      norm_num

/-- Integrating a completed square gives the head's linear covariance bound. -/
theorem head_covariance {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (2/3))
    (hg2 : IntervalIntegrable (fun x => g x^2) volume 0 (2/3)) :
    |∫ x in (0:ℝ)..(2/3), (x-1/3)*g x| ≤
      Real.sqrt ((2/81)*(∫ x in (0:ℝ)..(2/3), g x^2)) := by
  let q := fun x : ℝ => x-1/3
  let J := ∫ x in (0:ℝ)..(2/3), q x*g x
  let k := (81/2)*J
  have hq : Continuous q := continuous_id.sub continuous_const
  have hqg : IntervalIntegrable (fun x => q x*g x) volume 0 (2/3) :=
    hg.continuousOn_mul hq.continuousOn
  have hq2 : IntervalIntegrable (fun x => q x^2) volume 0 (2/3) := (hq.pow 2).intervalIntegrable (μ := volume) 0 (2/3)
  have hn := intervalIntegral.integral_nonneg_of_forall (by norm_num : (0:ℝ) ≤ 2/3)
    (fun x => sq_nonneg (g x-k*q x)) (μ := volume)
  have he : (∫ x in (0:ℝ)..(2/3), (g x-k*q x)^2) = (∫ x in (0:ℝ)..(2/3), g x^2) -
      (2*k)*J + k^2*(2/81) := by
    calc
      _ = ∫ x in (0:ℝ)..(2/3), (g x^2 - (2*k)*(q x*g x)) + k^2*q x^2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hg2.sub (hqg.const_mul _)) (hq2.const_mul _),
          intervalIntegral.integral_sub hg2 (hqg.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          show (∫ x in (0:ℝ)..(2/3), q x^2) = 2/81 from linear_weight_square]
  rw [he] at hn
  change |J| ≤ _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  dsimp only [k] at hn
  linarith only [hn]



/-- Appendix B, equation (headmass). The same slope profile determines both
the weighted gap and the variance in the lower bound. -/
theorem headmass {c : ℝ → ℝ} {u v f : ℝ} (hf : 0 < f) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : IntervalIntegrable c volume 0 (2/3))
    (hb : ∀ x ∈ Icc 0 (2/3), c x ∈ Icc (1/4) 4)
    (hm : (∫ x in (0:ℝ)..(2/3), c x) = 2/3*u) :
    let H := 9*f/8
    let D := 3*(v+f*u)/8
    let DL := 3*(v-f*u)/8
    let a := fun x : ℝ => 3*f/4-H*x
    let t := fun x : ℝ => D-H*(∫ y in (0:ℝ)..x, c y)
    let I := ∫ x in (0:ℝ)..(2/3), (c x-u)^2
    let N := ∫ x in (0:ℝ)..(2/3), c x*|a x - max (t x) 0|
    let Z := |4/(9*f)*(D^2-(max DL 0)^2)-f*u/4|
    max (Z-f*Real.sqrt (I/32)) 0 ≤ N := by
  intro H D DL a t I N Z
  let T := fun x => max (t x) 0
  let g := fun x => c x-u
  let q := fun x : ℝ => x-1/3
  let J := ∫ x in (0:ℝ)..(2/3), q x*g x
  let B := 4/(9*f)*(D^2 - (max DL 0)^2)
  have hl : (0:ℝ) ≤ 2/3 := by norm_num
  have hH : 0 < H := by dsimp [H]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc0 (x : ℝ) (hx : x ∈ Icc 0 (2/3)) : 0 ≤ c x := by linarith [(hb x hx).1]
  have hg : IntervalIntegrable g volume 0 (2/3) := hc.sub intervalIntegrable_const
  have hq : Continuous q := continuous_id.sub continuous_const
  have hqint : IntervalIntegrable q volume 0 (2/3) := hq.intervalIntegrable _ _
  have hqg := hg.continuousOn_mul hq.continuousOn
  have hJ : |J| ≤ Real.sqrt ((2/81)*I) := head_covariance hg (interval_sq_of_bound hl hg
    (C := 4+|u|) (by
      intro y hy
      have hcy : |c y| ≤ 4 := abs_le.mpr ⟨by linarith [(hb y hy).1], (hb y hy).2⟩
      change |c y-u| ≤ 4+|u|
      linarith only [abs_sub (c y) u, hcy]))
  have hqzero : (∫ x in (0:ℝ)..(2/3), q x) = 0 := by
    dsimp [q]
    rw [intervalIntegral.integral_sub (show IntervalIntegrable (fun x : ℝ => x) volume 0 (2/3)
      from continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const]
    norm_num
  have hA : (∫ x in (0:ℝ)..(2/3), c x*a x) = f*u/4-H*J := by
    calc
      _ = ∫ x in (0:ℝ)..(2/3), ((3*f/8)*c x-H*(q x*g x))-(H*u)*q x := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [a,H,g,q]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub ((hc.const_mul _).sub (hqg.const_mul _))
            (hqint.const_mul _), intervalIntegral.integral_sub (hc.const_mul _) (hqg.const_mul _)]
        simp only [intervalIntegral.integral_const_mul, hm, hqzero, mul_zero, sub_zero, J]
        ring
  have hDL : D-H*(∫ y in (0:ℝ)..(2/3), c y) = DL := by rw [hm]; dsimp [D, H, DL]; ring
  have hT : (∫ x in (0:ℝ)..(2/3), c x*T x) = B := by
    have hh := integral_positive_coefficient hc hH hD
    rw [hDL] at hh
    change (∫ x in (0:ℝ)..(2/3), c x*max (D-H*(∫ y in (0:ℝ)..x, c y)) 0) = B
    rw [hh]
    dsimp [B,H]
    ring
  have ha : Continuous a := continuous_const.sub (continuous_const.mul continuous_id)
  have ht : ContinuousOn T [[(0:ℝ),2/3]] :=
    (continuousOn_const.sub (continuousOn_const.mul
      (intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc))).sup continuousOn_const
  have hN : |B-(f*u/4-H*J)| ≤ N := by
    rw [← hT, ← hA, ← intervalIntegral.integral_sub (hc.mul_continuousOn ht)
      (hc.mul_continuousOn ha.continuousOn)]
    refine (intervalIntegral.abs_integral_le_integral_abs hl).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro x hx
    change |c x*T x-c x*a x| = c x*|a x-T x|
    rw [← mul_sub, abs_mul, abs_of_nonneg (hc0 x (by rwa [uIcc_of_le hl] at hx)), abs_sub_comm]
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hl (fun x => sq_nonneg (c x-u))
  have hscale : Real.sqrt ((2/81)*I) = (8/9)*Real.sqrt (I/32) := by
    have h1 := Real.sq_sqrt (show 0 ≤ (2/81)*I by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ I/32 by positivity)
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [h1,h2]
  have hHJ : |H*J| ≤ f*Real.sqrt (I/32) := by
    rw [abs_mul, abs_of_nonneg hH.le]
    rw [hscale] at hJ
    calc
      _ ≤ H*((8/9)*Real.sqrt (I/32)) := mul_le_mul_of_nonneg_left hJ hH.le
      _ = _ := by dsimp [H]; ring
  have habs := abs_sub_le B (f*u/4-H*J) (f*u/4)
  have hneg : f*u/4-H*J-f*u/4 = -(H*J) := by ring
  rw [hneg, abs_neg] at habs
  refine max_le ?_ (intervalIntegral.integral_nonneg hl (fun x hx => mul_nonneg (hc0 x hx) (abs_nonneg _)))
  change |B-f*u/4|-_ ≤ _
  linarith only [habs,hN,hHJ]


end Feedback.Head






