import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! The head residual weight and both variance bounds in Appendices B and C.5. -/
noncomputable section
namespace Feedback.HeadWeight
open MeasureTheory Set

/-- Clamp only the integration endpoint outside the head. On the head this is
exactly the manuscript's switching expression. -/
def switchValue (c : ℝ → ℝ) (f u v x : ℝ) : ℝ :=
  (v+f*u-2*f)/2 + 3*f/2*(x - ∫ t in (0:ℝ)..max 0 (min x (2/3)), c t)

def active (c : ℝ → ℝ) (f u v : ℝ) : Set ℝ := {x | 0 < switchValue c f u v x}

theorem active_measurable {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 (2/3))
    (f u v : ℝ) : MeasurableSet (active c f u v) := by
  have hp := intervalIntegral.continuousOn_primitive_interval' hc left_mem_uIcc
  have hclip : Continuous (fun x : ℝ => max 0 (min x (2/3))) := by fun_prop
  have hi := hp.comp_continuous hclip (by
    intro x
    rw [uIcc_of_le (by norm_num)]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩)
  have hd : Continuous (switchValue c f u v) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub hi))
  exact isOpen_lt continuous_const hd |>.measurableSet

def pulse (P : Set ℝ) : ℝ → ℝ := P.indicator fun _ => 1

theorem pulse_int {P : Set ℝ} (hP : MeasurableSet P) (a b : ℝ) :
    IntervalIntegrable (pulse P) volume a b :=
  ⟨(intervalIntegrable_const (a := a) (b := b) (c := (1:ℝ)) (μ := volume)).1.indicator hP,
   (intervalIntegrable_const (a := a) (b := b) (c := (1:ℝ)) (μ := volume)).2.indicator hP⟩

def weight (P : Set ℝ) (x : ℝ) : ℝ := ∫ t in x..(2/3:ℝ), pulse P t

def residual (P : Set ℝ) (θ x : ℝ) : ℝ := weight P x - θ*(1/3-x)

theorem weight_cont {P : Set ℝ} (hP : MeasurableSet P) : Continuous (weight P) := by
  have h := (intervalIntegral.continuous_primitive (pulse_int hP) (2/3:ℝ)).neg
  have he : weight P = fun x => -(∫ t in (2/3:ℝ)..x, pulse P t) := by
    funext x
    change (∫ t in x..(2/3:ℝ), pulse P t) = -(∫ t in (2/3:ℝ)..x, pulse P t)
    exact intervalIntegral.integral_symm (f := pulse P) (μ := volume) (2/3) x
  rw [he]
  exact h

theorem residual_cont {P : Set ℝ} (hP : MeasurableSet P) (θ : ℝ) :
    Continuous (residual P θ) :=
  (weight_cont hP).sub (continuous_const.mul (continuous_const.sub continuous_id))

/-- Integrating the actual switch gives the improved slope constant for the
corrected weight, including intervals crossing switching points. -/
theorem residual_increment {P : Set ℝ} (hP : MeasurableSet P)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (x y : ℝ) :
    |residual P θ x - residual P θ y| ≤ (1-θ)*|x-y| := by
  have hg := intervalIntegral.integral_add_adjacent_intervals (pulse_int hP x y)
    (pulse_int hP y (2/3))
  have h : residual P θ x - residual P θ y = ∫ t in x..y, pulse P t - θ := by
    rw [intervalIntegral.integral_sub (pulse_int hP x y) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold residual weight
    linarith
  rw [h,abs_sub_comm x y]
  convert intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := fun t => pulse P t - θ) (C := 1-θ) (fun t _ => ?_) using 1
  · rw [Real.norm_eq_abs]
  · rw [Real.norm_eq_abs]
    by_cases ht : t ∈ P
    · simp only [pulse, indicator_of_mem ht, abs_of_nonneg (by linarith : 0 ≤ 1-θ)]
      exact le_rfl
    · simp only [pulse, indicator_of_notMem ht, zero_sub, abs_neg, abs_of_nonneg hθ]
      linarith

def mean (r : ℝ → ℝ) : ℝ := (3/2:ℝ)*(∫ x in (0:ℝ)..(2/3:ℝ), r x)

def variance (r : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..(2/3:ℝ), (r x-mean r)^2

private theorem variance_le (r : ℝ → ℝ) (hr : Continuous r) (a : ℝ) :
    variance r ≤ ∫ x in (0:ℝ)..(2/3:ℝ), (r x-a)^2 := by
  have hlin : ∫ x in (0:ℝ)..(2/3:ℝ), (r x - mean r) = 0 := by
    rw [intervalIntegral.integral_sub (hr.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold mean
    ring
  let m := mean r
  have he (x : ℝ) : (r x-a)^2 =
      ((r x-m)^2+(2*(m-a))*(r x-m))+(m-a)^2 := by ring
  simp_rw [he]
  have hC : Continuous (fun x => r x-m) := hr.sub continuous_const
  have hF : Continuous (fun x => (r x-m)^2) := hC.pow 2
  have hG : Continuous (fun x => 2*(m-a)*(r x-m)) := continuous_const.mul hC
  have hFG : Continuous (fun x => (r x-m)^2+2*(m-a)*(r x-m)) := hF.add hG
  rw [intervalIntegral.integral_add (hFG.intervalIntegrable ..) intervalIntegrable_const,
       intervalIntegral.integral_add (hF.intervalIntegrable ..) (hG.intervalIntegrable ..),
       intervalIntegral.integral_const_mul, show (∫ x in (0:ℝ)..(2/3:ℝ), (r x-m)) = 0 from hlin,
       intervalIntegral.integral_const, smul_eq_mul]
  change (∫ x in (0:ℝ)..(2/3:ℝ), (r x-m)^2) ≤ _
  nlinarith [sq_nonneg (m-a)]

theorem variance_general {P : Set ℝ} (hP : MeasurableSet P)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) :
    variance (residual P θ) ≤ (2/81)*(1-θ)^2 := by
  let r := residual P θ
  have hr := residual_cont hP θ
  have hi := variance_le r hr (r (1/3))
  have hp (x : ℝ) : (r x-r (1/3))^2 ≤ (1-θ)^2*(x-1/3)^2 := by
    have h := residual_increment hP hθ hθ' x (1/3)
    have hs := mul_self_le_mul_self (abs_nonneg _) h
    rw [← sq, sq_abs, ← sq, mul_pow, sq_abs] at hs
    exact hs
  have hj := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 2/3)
    (((hr.sub continuous_const).pow 2).intervalIntegrable ..)
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable ..)
    (fun x _ => hp x)
  refine hi.trans (hj.trans_eq ?_)
  change (∫ x in (0:ℝ)..(2/3:ℝ), (1-θ)^2*(x-1/3)^2) = _
  rw [intervalIntegral.integral_const_mul,
     intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x^2), integral_pow]
  ring

private theorem variance_initially_constant {P : Set ℝ} (hP : MeasurableSet P) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 2/3) (hzero : ∀ t ∈ Icc 0 a, t ∉ P) :
    variance (weight P) ≤ (2/3-a)^3/3 := by
  let g := weight P
  have hg := weight_cont hP
  have same (x : ℝ) (hx : x ∈ Icc 0 a) : g x = g a := by
    have h := intervalIntegral.integral_add_adjacent_intervals (pulse_int hP x a)
      (pulse_int hP a (2/3))
    have hz : (∫ t in x..a, pulse P t) = 0 := by
      calc
        _ = ∫ _ in x..a, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hx.2]
          intro t ht
          exact indicator_of_notMem (hzero t ⟨hx.1.trans ht.1,ht.2⟩) _
        _ = _ := by simp
    change (∫ t in x..(2/3:ℝ), pulse P t) = _
    rw [← h,hz,zero_add]
    rfl
  let F := fun x => (g x-g a)^2
  have hF : Continuous F := (hg.sub continuous_const).pow 2
  have left : (∫ x in (0:ℝ)..a, F x) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..a, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ha]
        intro x hx
        simp [F,same x hx]
      _ = _ := by simp
  have right : (∫ x in a..(2/3:ℝ), F x) ≤ ∫ x in a..(2/3:ℝ), (x-a)^2 := by
    apply intervalIntegral.integral_mono_on ha' (hF.intervalIntegrable ..)
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable ..)
    intro x _
    have h := residual_increment hP (θ := 0) (by norm_num) (by norm_num) x a
    simp only [residual, zero_mul, sub_zero, one_mul] at h
    have h' := mul_self_le_mul_self (abs_nonneg _) h
    change (weight P x-weight P a)^2 ≤ (x-a)^2
    simpa only [← sq, sq_abs] using h'
  have h := variance_le g hg (g a)
  change _ ≤ ∫ x in (0:ℝ)..(2/3:ℝ), F x at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 a)
        (hF.intervalIntegrable a (2/3)),left,zero_add] at h
  refine h.trans (right.trans_eq ?_)
  rw [intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x^2), integral_pow]
  ring

/-- In the low region the actual switch is zero until the indicated cutoff.
Only the lower slope bound enters this estimate. -/
theorem variance_low {c : ℝ → ℝ} {u v : ℝ} (hc : IntervalIntegrable c volume 0 (2/3))
    (hlo : ∀ x ∈ Icc 0 (2/3:ℝ), 1/4 ≤ c x)
    (huv : 1/2 ≤ u+v) (huv' : u+v ≤ 2) :
    (135/1024:ℝ)*variance (weight (active c 1 u v))
      ≤ (5/162)*(max ((u+v)/2-1/4) 0)^3 := by
  let a := (8/9)*(1-(u+v)/2)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha' : a ≤ 2/3 := by dsimp [a]; linarith
  have hbound := variance_initially_constant (active_measurable hc 1 u v) ha ha' (by
    intro x hx
    have hx' := hx.2.trans ha'
    have hsub : uIcc 0 x ⊆ uIcc 0 (2/3:ℝ) := by
      rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc le_rfl hx'
    have hin := intervalIntegral.integral_mono_on hx.1 intervalIntegrable_const (hc.mono_set hsub)
      (fun t ht => hlo t ⟨ht.1,ht.2.trans hx'⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hin
    change ¬ 0 < switchValue c 1 u v x
    rw [switchValue, min_eq_left hx', max_eq_right hx.1]
    dsimp [a] at hx
    linarith [hx.2])
  rw [max_eq_left (by linarith : 0 ≤ (u+v)/2-1/4)]
  dsimp [a] at hbound
  linarith

/-- The centered residual equals the displayed formula with the uncorrected
mean: the affine correction has zero integral on the entire head. -/
theorem variance_eq_paper {P : Set ℝ} (hP : MeasurableSet P) (θ : ℝ) :
    variance (residual P θ) =
      ∫ x in (0:ℝ)..(2/3:ℝ), (weight P x-mean (weight P)-θ*(1/3-x))^2 := by
  have hm : mean (residual P θ) = mean (weight P) := by
    unfold mean residual
    have hl : Continuous (fun x : ℝ => 1/3-x) := continuous_const.sub continuous_id
    have ht : Continuous (fun x : ℝ => θ*(1/3-x)) := continuous_const.mul hl
    rw [intervalIntegral.integral_sub ((weight_cont hP).intervalIntegrable ..)
      (ht.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1/3:ℝ)) (g := fun x : ℝ => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable ..),
      integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  unfold variance
  rw [hm]
  apply intervalIntegral.integral_congr
  intro x _
  unfold residual
  ring

/-- Coefficient of the fast-scale variance, before division by 1−5B. -/
theorem general_head_budget {c : ℝ → ℝ} (hc : IntervalIntegrable c volume 0 (2/3))
    {θ f : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2) (hf : 0 ≤ f) (u v : ℝ) :
    (135*f/1024)*variance (residual (active c f u v) θ) ≤ 5*f*(1-θ)^2/1536 := by
  have h := variance_general (active_measurable hc f u v) hθ hθ'
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 135*f/1024 by positivity)
  linarith

end Feedback.HeadWeight
