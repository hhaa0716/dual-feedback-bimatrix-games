import Feedback.ErrorLedger
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The two temporal potentials from Appendix C, with the constant shift on
the long clock. The separated form of P gives a one-variable primitive in
the fast variable. The spline derivative bound includes all knots. -/
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Feedback.PotentialFunctions

def p₁ (z : ℝ) : ℝ :=
  -0.0427485*z - 0.0013913 - 0.0031323*(z-1) +
  0.0454358*max (z-1) 0 + 0.0159892*max (z-5/4) 0

def p₂ (v : ℝ) : ℝ :=
  0.0427485*v + 0.0069119*max (v-1) 0 - 0.0543551*max (v-5/4) 0

def P (z v : ℝ) : ℝ := p₁ z + p₂ v

theorem p₁_continuous : Continuous p₁ := by unfold p₁; fun_prop
theorem p₂_continuous : Continuous p₂ := by unfold p₂; fun_prop

private theorem posPart_delta {x y : ℝ} (h : x ≤ y) (k : ℝ) :
    0 ≤ max (y-k) 0 - max (x-k) 0 ∧ max (y-k) 0 - max (x-k) 0 ≤ y-x := by
  by_cases hx : 0 ≤ x-k
  · rw [max_eq_left hx, max_eq_left (show 0 ≤ y-k by linarith)]; constructor <;> linarith
  · rw [max_eq_right (le_of_not_ge hx)]
    rcases le_total 0 (y-k) with hy | hy
    · rw [max_eq_left hy]; constructor <;> linarith
    · rw [max_eq_right hy]; constructor <;> linarith

private theorem lip_of_order_bounds (f : ℝ → ℝ) (L : ℝ)
    (h : ∀ x y : ℝ, x ≤ y → -(L*(y-x)) ≤ f y-f x ∧ f y-f x ≤ L*(y-x)) (x y : ℝ) :
    |f x-f y| ≤ L*|x-y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact abs_le.mpr (h x y hxy)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_le.mpr (h y x hyx)

theorem p₁_lip (x y : ℝ) : |p₁ x-p₁ y| ≤ 0.1073058*|x-y| := by
  apply lip_of_order_bounds
  intro x y hxy
  obtain ⟨h1,h2⟩ := posPart_delta hxy 1
  obtain ⟨h3,h4⟩ := posPart_delta hxy (5/4)
  unfold p₁
  constructor <;> linarith only [hxy,h1,h2,h3,h4]

theorem p₂_lip (x y : ℝ) : |p₂ x-p₂ y| ≤ 0.1040155*|x-y| := by
  apply lip_of_order_bounds
  intro x y hxy
  obtain ⟨h1,h2⟩ := posPart_delta hxy 1
  obtain ⟨h3,h4⟩ := posPart_delta hxy (5/4)
  unfold p₂
  constructor <;> linarith only [hxy,h1,h2,h3,h4]

theorem P_lip (z z' v v' : ℝ) :
    |P z v-P z' v'| ≤ 0.1073058*(|z-z'|+|v-v'|) := by
  rw [P,P,show p₁ z+p₂ v-(p₁ z'+p₂ v') = (p₁ z-p₁ z')+(p₂ v-p₂ v') by ring]
  exact (abs_add_le _ _).trans (by linarith only [p₁_lip z z',p₂_lip v v',abs_nonneg (v-v')])

private theorem p₁_small {z : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4) : |p₁ z| ≤ 1/5 := by
  obtain ⟨hl,hr⟩ := hz
  unfold p₁
  simp only [max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem p₂_small {v : ℝ} (hv : v ∈ Icc (1/4:ℝ) 4) : |p₂ v| ≤ 1/5 := by
  obtain ⟨hl,hr⟩ := hv
  unfold p₂
  simp only [max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem p₁_abs {z : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4) : |p₁ z| ≤ 0.5 :=
  (p₁_small hz).trans (by norm_num)

theorem p₂_abs {v : ℝ} (hv : v ∈ Icc (1/4:ℝ) 4) : |p₂ v| ≤ 0.25 :=
  (p₂_small hv).trans (by norm_num)

theorem P_abs {z v : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4) (hv : v ∈ Icc (1/4:ℝ) 4) :
    |P z v| ≤ 0.521585 :=
  (abs_add_le _ _).trans (by linarith only [p₁_small hz,p₂_small hv])

private def hinge (k t : ℝ) : ℝ := (max (t-k) 0)^2
private def hingeSlope (k t : ℝ) : ℝ := 2*max (t-k) 0

private def qc : Clock → ℝ
  | .short => 0.0168372
  | .long => 0.0166372

def Q (c : Clock) (t : ℝ) : ℝ :=
  qc c + 0.0120799*(t-1)
    - 0.005266*(hinge (3/4) t - hinge (5/4) t)
    - 0.0013165*(hinge 1 t - hinge (3/2) t)
    - 0.0070612*(hinge (5/4) t - hinge (7/4) t)

private def qSlope (t : ℝ) : ℝ :=
  0.0120799
    - 0.005266*(hingeSlope (3/4) t - hingeSlope (5/4) t)
    - 0.0013165*(hingeSlope 1 t - hingeSlope (3/2) t)
    - 0.0070612*(hingeSlope (5/4) t - hingeSlope (7/4) t)

private theorem hinge_deriv (k t : ℝ) : HasDerivAt (hinge k) (hingeSlope k t) t := by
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

private theorem Q_deriv (c : Clock) (t : ℝ) : HasDerivAt (Q c) (qSlope t) t := by
  have h := ((((hasDerivAt_id t).sub_const 1).const_mul 0.0120799).const_add (qc c)).sub
    (((hinge_deriv (3/4) t).sub (hinge_deriv (5/4) t)).const_mul 0.005266)
  have h' := (h.sub (((hinge_deriv 1 t).sub (hinge_deriv (3/2) t)).const_mul 0.0013165)).sub
    (((hinge_deriv (5/4) t).sub (hinge_deriv (7/4) t)).const_mul 0.0070612)
  convert h' using 1 <;> first | rfl | simp only [qSlope, mul_one]

theorem Q_continuous (c : Clock) : Continuous (Q c) :=
  continuous_iff_continuousAt.mpr (fun t => (Q_deriv c t).continuousAt)

private theorem qSlope_abs (t : ℝ) : |qSlope t| ≤ 0.0120799 := by
  have pair (k k' : ℝ) (h : k'-k = 1/2) :
      0 ≤ hingeSlope k t - hingeSlope k' t ∧ hingeSlope k t - hingeSlope k' t ≤ 1 := by
    have he := posPart_delta (show t-k' ≤ t-k by linarith) 0
    simp only [sub_zero] at he
    unfold hingeSlope
    constructor <;> linarith only [h,he.1,he.2]
  obtain ⟨ha,hb⟩ := pair (3/4) (5/4) (by norm_num)
  obtain ⟨hc,hd⟩ := pair 1 (3/2) (by norm_num)
  obtain ⟨he,hf⟩ := pair (5/4) (7/4) (by norm_num)
  unfold qSlope
  apply abs_le.mpr
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

theorem Q_lip (c : Clock) (x y : ℝ) : |Q c x-Q c y| ≤ 0.0120799*|x-y| := by
  let L : ℝ≥0 := ⟨0.0120799,by norm_num⟩
  have h : LipschitzWith L (Q c) := lipschitzWith_of_nnnorm_deriv_le
    (fun t => (Q_deriv c t).differentiableAt) (fun t => by
      change ‖deriv (Q c) t‖ ≤ (L:ℝ)
      rw [(Q_deriv c t).deriv, Real.norm_eq_abs]
      exact qSlope_abs t)
  exact h.dist_le_mul x y

theorem Q_abs (c : Clock) {t : ℝ} (ht : t ∈ Icc (1/4:ℝ) 4) :
    |Q c t| ≤ ErrorLedger.MQ c := by
  have ht1 : |t-1| ≤ 3 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : |Q c 1| ≤ 0.017 := by cases c <;> norm_num [Q,qc,hinge,max_def]
  have h := abs_add_le (Q c t-Q c 1) (Q c 1)
  rw [sub_add_cancel] at h
  have hM : 0.017+0.0120799*3 ≤ ErrorLedger.MQ c := by cases c <;> norm_num [ErrorLedger.MQ]
  linarith only [h,h1,Q_lip c t 1,ht1,hM]

end Feedback.PotentialFunctions
