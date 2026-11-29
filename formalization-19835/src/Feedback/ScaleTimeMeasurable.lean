import Feedback.ScaleIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint measurability of the actual support on scale and physical time.
The integration limits in both prefix and suffix may move. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.ScaleIntegrals

/-- Bochner integration of a measurable, parameterized integrand on an
interval with two measurable endpoints. This uses oriented intervals and
therefore also applies outside the unit scale interval. -/
theorem measurable_moving_interval {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω × ℝ → ℝ} (hF : Measurable F) {l r : Ω → ℝ}
    (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun z => ∫ x in l z..r z, F (z,x)) := by
  have H {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun z => ∫ x in Ioc (a z) (b z), F (z,x)) := by
    let E := {p : Ω × ℝ | a p.1 < p.2 ∧ p.2 ≤ b p.1}
    have hs : MeasurableSet E := (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have hm := (hF.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hm.measurable using 1
    funext z
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact (H hl hr).sub (H hr hl)

theorem measurable_stepProfile_time {K : ℕ} {A : Fin K → ℝ → ℝ} (hA : ∀ i, Measurable (A i)) :
    Measurable (fun p : ℝ × ℝ => stepProfile (fun i => A i p.1) p.2) := by
  let table := fun p : ℝ × ℕ => extendByZero (fun i => A i p.1) p.2
  have ht : Measurable table := by
    apply measurable_from_prod_countable_left
    intro i
    dsimp only [table, extendByZero]
    split_ifs <;> first | exact hA _ | exact measurable_const
  have hindex : Measurable (fun p : ℝ × ℝ => ⌈p.2*K⌉₊-1) :=
    (measurable_from_nat (f := fun i => i-1)).comp
    ((measurable_snd (α := ℝ) (β := ℝ)).mul_const (K:ℝ)).nat_ceil
  exact ht.comp (measurable_fst.prodMk hindex)

theorem measurable_continuumSupport {K : ℕ} {A : Fin K → ℝ → ℝ} {f η : ℝ → ℝ} (b κ : ℝ)
    (hA : ∀ i, Measurable (A i)) (hf : Measurable f) (hη : Measurable η) :
    Measurable (fun p : ℝ × ℝ => continuumSupport (fun i => A i p.1) (f p.1) (η p.1) b κ p.2) := by
  let G := fun p : ℝ × ℝ => gate (f p.1) p.2
  have hZ := measurable_stepProfile_time hA
  have hG : Measurable G := by
    unfold G gate
    exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (measurable_const.mul (hf.comp measurable_fst)) (by fun_prop)
  have mp : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hpre := measurable_moving_interval (hZ.comp mp)
    (measurable_const (a := (0:ℝ))) (measurable_snd (α := ℝ) (β := ℝ))
  have hsuf := measurable_moving_interval ((hG.mul hZ).comp mp)
    (measurable_snd (α := ℝ) (β := ℝ)) (measurable_const (a := (1:ℝ)))
  have hrow : Measurable (fun p : ℝ × ℝ => if p.2 ≤ 2/3 then 3/4*f p.1*(1-3*p.2/2) else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const) (by fun_prop) measurable_const
  have hU := hrow.max (measurable_const (a := (0:ℝ)))
  have hV := ((measurable_const (a := (3/4:ℝ))).mul (hsuf.sub (hG.mul hpre))).max
    (measurable_const (a := (0:ℝ)))
  have hW : Measurable (fun p : ℝ × ℝ => η p.1) := hη.comp measurable_fst
  exact hZ.mul (measurable_const.mul ((hU.add hV).sub (measurable_const.mul
    ((hU.div (measurable_const.sub hW)).min (hV.div hW)))))

theorem continuum_integral_measurable {K : ℕ} {A : Fin K → ℝ → ℝ} {f η : ℝ → ℝ} (b κ : ℝ)
    (hA : ∀ i, Measurable (A i)) (hf : Measurable f) (hη : Measurable η) :
    Measurable (fun t => ∫ x in (0:ℝ)..1,
      continuumSupport (fun i => A i t) (f t) (η t) b κ x) :=
  measurable_moving_interval (measurable_continuumSupport b κ hA hf hη)
    measurable_const measurable_const

theorem continuum_intervalIntegrable {K H : ℕ} (hK : 0 < K) (hH : 3*H=2*K)
    {S b κ : ℝ} (hS : 0 ≤ S) {A : Fin K → ℝ → ℝ} {f η : ℝ → ℝ}
    (hA : ∀ i, Measurable (A i)) (hf : Measurable f) (hη : Measurable η)
    (hAs : ∀ i t, t ∈ Icc 0 S → A i t ∈ Icc 0 4)
    (hfs : ∀ t ∈ Icc 0 S, f t ∈ Icc 0 2)
    (hηs : ∀ t ∈ Icc 0 S, 0 < η t ∧ η t < 1 ∧ b ≤ η t ∧ b ≤ 1-η t)
    (hb : 0 ≤ b) (hκ : κ ∈ Icc 0 1) :
    IntervalIntegrable (fun t => ∫ x in (0:ℝ)..1,
      continuumSupport (fun i => A i t) (f t) (η t) b κ x) volume 0 S := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (continuum_integral_measurable b κ hA hf hη).aestronglyMeasurable (24+297/(K:ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hmem := Ioc_subset_Icc_self ht
  obtain ⟨he,he',hbe,hbe'⟩ := hηs t hmem
  have hft := hfs t hmem
  let A₀ := fun i => A i t
  let g := ScaleCoefficients.cellGate K H (f t)
  let d := discreteSupport H A₀ (f t) (η t) b κ
  have hk := Nat.cast_pos (α := ℝ).mpr hK
  have hm : ∑ j, g j ≤ (3/2:ℝ)*K := by
    rw [ScaleCoefficients.cellGate_mass hK hH]
    exact mul_le_mul_of_nonneg_right (by linarith [hft.2]) hk.le
  have hD (i : Fin K) : d i ∈ Icc 0 24 := by
    have h := ScaleCoefficients.scaled_value_range hK H (f t) g A₀ hft
      (ScaleCoefficients.cellGate_nonneg (f t) hft.1) (fun j => hAs j t hmem) hm i
      he he' ⟨hb, by linarith⟩ hκ
    exact ⟨mul_nonneg (hAs i t hmem).1 h.1,
      (mul_le_mul (hAs i t hmem).2 h.2 h.1 (by norm_num)).trans (by norm_num)⟩
  have hsum : (∑ i, d i)/(K:ℝ) ∈ Icc 0 24 := by
    refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (hD i).1)) hk.le, (div_le_iff₀ hk).mpr ?_⟩
    calc _ ≤ ∑ _i : Fin K, (24:ℝ) := Finset.sum_le_sum (fun i _ => (hD i).2)
         _ = _ := by simp [mul_comm]
  have htrack := support_average_error hK hH A₀ (fun j => hAs j t hmem) hft
    he he' hb hbe hbe' hκ
  change |(∑ i, d i)/(K:ℝ) - _| ≤ _ at htrack
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp htrack).2, hsum.1],
    by linarith [(abs_le.mp htrack).1, hsum.2]⟩

end Feedback.ScaleIntegrals
