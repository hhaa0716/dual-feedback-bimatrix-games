import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# The common separating weight in Sections 3 and 4

The two coordinates are the two payoffs against the same row feedback.
The half-plane cuts off a triangle at the upper-right corner of the unit square.
-/

namespace Feedback.Support

open MeasureTheory

def feasible (η b X Y : ℝ) : Prop :=
  0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ (1 - η) * X + η * Y ≤ 1 - b

noncomputable def value (η b U V : ℝ) : ℝ :=
  max U 0 + max V 0 - b * min (max U 0 / (1 - η)) (max V 0 / η)

/-- Every payoff pair in the shared half-plane obeys the support inequality. -/
theorem bound {η b X Y U V : ℝ} (hη : 0 < η) (hη' : η < 1)
    (hp : feasible η b X Y) : U * X + V * Y ≤ value η b U V := by
  obtain ⟨hx, hx', hy, hy', hf⟩ := hp
  let u := max U 0
  let v := max V 0
  let m := min (u / (1 - η)) (v / η)
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hm : 0 ≤ m := le_min (div_nonneg hu (by linarith)) (div_nonneg hv hη.le)
  have hmu : m * (1 - η) ≤ u :=
    (le_div_iff₀ (by linarith : 0 < 1-η)).mp (min_le_left _ _)
  have hmv : m * η ≤ v := (le_div_iff₀ hη).mp (min_le_right _ _)
  have hcost : b ≤ (1 - η) * (1-X) + η * (1-Y) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hcost hm
  have h2 := mul_le_mul_of_nonneg_right hmu (sub_nonneg.mpr hx')
  have h3 := mul_le_mul_of_nonneg_right hmv (sub_nonneg.mpr hy')
  have h4 : U*X ≤ u*X := mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  have h5 : V*Y ≤ v*Y := mul_le_mul_of_nonneg_right (le_max_left _ _) hy
  change U * X + V * Y ≤ u + v - b * m
  linarith only [h1, h2, h3, h4, h5]

/-- The right side is attained even when either coefficient is negative. -/
theorem attained {η b : ℝ} (hη : 0 < η) (hη' : η < 1)
    (hb : 0 ≤ b) (hbη : b ≤ η) (hbη' : b ≤ 1-η) (U V : ℝ) :
    ∃ X Y, feasible η b X Y ∧ U*X + V*Y = value η b U V := by
  have he : 0 < 1-η := by linarith
  by_cases hU : 0 ≤ U
  · by_cases hV : 0 ≤ V
    · by_cases hcmp : U/(1-η) ≤ V/η
      · refine ⟨1-b/(1-η), 1, ⟨?_, ?_, by norm_num, by norm_num, ?_⟩, ?_⟩
        · exact sub_nonneg.mpr ((div_le_one he).mpr hbη')
        · exact sub_le_self _ (div_nonneg hb he.le)
        · field_simp; linarith
        · simp only [value, max_eq_left hU, max_eq_left hV, min_eq_left hcmp]
          ring
      · refine ⟨1, 1-b/η, ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩, ?_⟩
        · exact sub_nonneg.mpr ((div_le_one hη).mpr hbη)
        · exact sub_le_self _ (div_nonneg hb hη.le)
        · field_simp; linarith
        · simp only [value, max_eq_left hU, max_eq_left hV, min_eq_right (le_of_not_ge hcmp)]
          ring
    · refine ⟨1, 0, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith⟩, ?_⟩
      simp [value, max_eq_left hU, max_eq_right (le_of_not_ge hV),
        min_eq_right (div_nonneg hU he.le)]
  · by_cases hV : 0 ≤ V
    · refine ⟨0, 1, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith⟩, ?_⟩
      simp [value, max_eq_right (le_of_not_ge hU), max_eq_left hV,
        min_eq_left (div_nonneg hV hη.le)]
    · refine ⟨0, 0, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith⟩, ?_⟩
      simp [value, max_eq_right (le_of_not_ge hU), max_eq_right (le_of_not_ge hV)]

/-- The support is 1-Lipschitz in the coefficient pair for the ℓ¹ norm. -/
theorem lipschitz {η b : ℝ} (hη : 0 < η) (hη' : η < 1)
    (hb : 0 ≤ b) (hbη : b ≤ η) (hbη' : b ≤ 1-η) (U V U' V' : ℝ) :
    |value η b U V - value η b U' V'| ≤ |U-U'| + |V-V'| := by
  have oneWay (u v u' v' : ℝ) :
      value η b u v - value η b u' v' ≤ |u-u'|+|v-v'| := by
    obtain ⟨X,Y,hf,heq⟩ := attained hη hη' hb hbη hbη' u v
    have hbound := bound (U:=u') (V:=v') hη hη' hf
    obtain ⟨hx,hx',hy,hy',_⟩ := hf
    have scalar (a x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : a*x ≤ |a| := by
      calc a*x ≤ |a| * x := mul_le_mul_of_nonneg_right (le_abs_self _) h0
           _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
           _ = |a| := mul_one _
    nlinarith [scalar (u-u') X hx hx', scalar (v-v') Y hy hy']
  exact abs_le.mpr ⟨by
    have h := oneWay U' V' U V
    rw [abs_sub_comm U' U,abs_sub_comm V' V] at h
    linarith, oneWay U V U' V'⟩

/-- Fix one feedback time and its weight. Every future column choice, including
a time-dependent best response, then admits one common bound integrated against
its nonnegative time kernel. The measure can restrict the future time interval. -/
theorem future_integral {α J : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : α → ℝ) (pick : α → J) (X Y : J → ℝ) (U V κ η b : ℝ)
    (hη : 0 < η) (hη' : η < 1) (hk : 0 ≤ κ) (hp : ∀ j, feasible η b (X j) (Y j))
    (hw : ∀ᵐ t ∂μ, 0 ≤ w t) (hwint : Integrable w μ)
    (hint : Integrable (fun t => w t * (U*(κ*X (pick t)) + V*(κ*Y (pick t)))) μ) :
    (∫ t, w t * (U*(κ*X (pick t)) + V*(κ*Y (pick t))) ∂μ) ≤
      (∫ t, w t ∂μ) * (κ * value η b U V) := by
  rw [← integral_mul_const]
  apply integral_mono_ae hint (hwint.mul_const _) 
  filter_upwards [hw] with t ht
  apply mul_le_mul_of_nonneg_left _ ht
  calc U*(κ*X (pick t)) + V*(κ*Y (pick t)) =
          κ*(U*X (pick t) + V*Y (pick t)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (bound hη hη' (hp _)) hk

/-- The corresponding support on the reference triangle with the sum bound. -/
noncomputable def reference (U V : ℝ) : ℝ := max U 0 + max V 0 - min (max U 0) (max V 0) / 4

theorem reference_value (U V : ℝ) : value (1/2) (1/8) U V = reference U V := by
  unfold value reference
  have hh : (1:ℝ)-1/2 = 1/2 := by norm_num
  rw [hh]
  by_cases hc : max U 0 ≤ max V 0
  · rw [min_eq_left hc, min_eq_left (div_le_div_of_nonneg_right hc (by norm_num))]
    ring
  · rw [min_eq_right (le_of_not_ge hc), min_eq_right
      (div_le_div_of_nonneg_right (le_of_not_ge hc) (by norm_num))]
    ring

private theorem incoming_ratio {η u v : ℝ} (hη : 1/5 ≤ η) (hη' : η ≤ 1/2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (3*v/4) (5*max (u-v) 0/4) ≤
      min (u/(1-η)) (v/η) - 5*min u v/4 := by
  have h1 : 5*u/4 ≤ u/(1-η) := by
    apply (le_div_iff₀ (by linarith : 0 < 1-η)).mpr
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hη)]
  have h2 : 2*v ≤ v/η := by
    apply (le_div_iff₀ (by linarith : 0 < η)).mpr
    nlinarith [mul_nonneg hv (sub_nonneg.mpr hη')]
  by_cases h : v ≤ u
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    apply le_sub_iff_add_le.mpr
    apply le_min
    · linarith [min_le_right (3*v/4) (5*(u-v)/4)]
    · linarith [min_le_left (3*v/4) (5*(u-v)/4)]
  · rw [min_eq_left (le_of_not_ge h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    simp only [mul_zero, zero_div, min_eq_right (by positivity : 0 ≤ 3*v/4)]
    apply sub_nonneg.mpr
    exact le_min h1 (by linarith)

noncomputable def gainLeft (U V : ℝ) : ℝ :=
  min (3*(max V 0)/4) (5*max (max U 0-max V 0) 0/4)

noncomputable def gainRight (U V : ℝ) : ℝ := gainLeft V U

/-- The exact reference correction, with the scalar relation from the paper. -/
theorem difference {η b κ : ℝ} (hcal : κ*(2-5*b/4)=7/4) (U V : ℝ) :
    reference U V - κ * value η b U V =
      (1-κ)*|max U 0 - max V 0| +
        κ*b*(min (max U 0/(1-η)) (max V 0/η) - 5*min (max U 0) (max V 0)/4) := by
  unfold reference value
  by_cases h : max U 0 ≤ max V 0
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    linear_combination -(max U 0)*hcal
  · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    linear_combination -(max V 0)*hcal

theorem paper_parameters {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/5) :
    let b := s*(4/5)/(1-s)
    let κ := (7/4)/(2-s/(1-s))
    0 ≤ b ∧ 0 < κ ∧ κ ≤ 1 ∧ κ*(2-5*b/4)=7/4 := by
  dsimp
  have h0 : 0 < 1-s := by linarith
  have h1 : s/(1-s) ≤ 1/4 := by apply (div_le_iff₀ h0).mpr; linarith
  have h2 : 0 < 2-s/(1-s) := by linarith
  refine ⟨div_nonneg (by positivity) h0.le, div_pos (by norm_num) h2,
    (div_le_one h2).mpr (by linarith), ?_⟩
  have he : 2 - 5 * (s * (4/5) / (1-s)) / 4 = 2-s/(1-s) := by ring
  rw [he,div_mul_cancel₀ _ h2.ne']

theorem saving_left {η b κ : ℝ} (hη : 1/5 ≤ η) (hη' : η ≤ 1/2)
    (hk : 0 ≤ κ*b) (hcal : κ*(2-5*b/4)=7/4) (U V : ℝ) :
    (1-κ)*|max U 0-max V 0| + κ*b*gainLeft U V ≤
      reference U V - κ*value η b U V := by
  rw [difference hcal]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (incoming_ratio hη hη' (le_max_right _ _) (le_max_right _ _)) hk) _

theorem saving_right {η b κ : ℝ} (hη : 1/2 ≤ η) (hη' : η ≤ 4/5)
    (hk : 0 ≤ κ*b) (hcal : κ*(2-5*b/4)=7/4) (U V : ℝ) :
    (1-κ)*|max U 0-max V 0| + κ*b*gainRight U V ≤
      reference U V - κ*value η b U V := by
  have h := saving_left (η:=1-η) (by linarith) (by linarith) hk hcal V U
  have he : 1-(1-η)=η := by ring
  simpa only [gainRight, reference, value, he, abs_sub_comm (max V 0) (max U 0),
    add_comm (max V 0) (max U 0), min_comm (max V 0) (max U 0),
    min_comm (max V 0/η) (max U 0/(1-η))] using h

/-- One fixed separating weight is used on every panel at a given feedback time.
The number of panels is arbitrary; the paper uses 32. -/
theorem sum_saving {ι : Type*} (panels : Finset ι) (U V w : ι → ℝ)
    (hw : ∀ i ∈ panels, 0 ≤ w i) {η b κ : ℝ}
    (hη : 1/5 ≤ η) (hη' : η ≤ 4/5) (hk : 0 ≤ κ*b) (hcal : κ*(2-5*b/4)=7/4) :
    (∑ i ∈ panels, w i * ((1-κ)*|max (U i) 0-max (V i) 0|)) +
      min (∑ i ∈ panels, w i * (κ*b*gainLeft (U i) (V i)))
          (∑ i ∈ panels, w i * (κ*b*gainRight (U i) (V i))) ≤
      ∑ i ∈ panels, w i * (reference (U i) (V i) - κ*value η b (U i) (V i)) := by
  rcases le_total η (1/2) with h | h
  · refine le_trans (add_le_add_right (min_le_left _ _) _) ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (saving_left hη h hk hcal _ _) (hw i hi)
  · refine le_trans (add_le_add_right (min_le_right _ _) _) ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (saving_right h hη' hk hcal _ _) (hw i hi)

end Feedback.Support
