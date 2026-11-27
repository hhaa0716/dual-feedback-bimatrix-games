import Feedback.PhysicalProfileCoeffs
import Feedback.HeadSupportSaving
import Feedback.TailFiniteProfile

/-! Split the actual physical-scale support at 2/3. The common source weight
survives on the head; on the tail the factor kappa can be discarded with
the correct inequality for a nonnegative slope profile. -/
noncomputable section
namespace Feedback.PhysicalSupportSplit
open Set MeasureTheory PhysicalCoefficients
open scoped Interval

/-- Bare scale-step regularity, including the first endpoint x=0. -/
theorem step_regular {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ)
    (ha : ∀ i, a i ∈ Icc (1/4:ℝ) 4) :
    Measurable (ScaleIntegrals.stepProfile a) ∧
    IntervalIntegrable (ScaleIntegrals.stepProfile a) volume 0 1 ∧
    ∀ x ∈ Icc (0:ℝ) 1, ScaleIntegrals.stepProfile a x ∈ Icc (1/4:ℝ) 4 := by
  obtain ⟨hm, hr⟩ := TailCoordinates.stepProfile_range hK ha
  refine ⟨hm, ?_, hr⟩
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
  apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 4
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h := hr x ⟨hx.1.le,hx.2⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [h.1])]
  exact h.2

private theorem row_zero {η b y : ℝ} (hη : 0 ≤ η) :
    Support.value η b 0 y = max y 0 := by
  have hn : 0 ≤ max y 0 / η := div_nonneg (le_max_right _ _) hη
  simp [Support.value,min_eq_left hn]

/-- Exact scale integral with the same parameter eta throughout. -/
theorem profile_split {c : ℝ → ℝ} {f u v η b κ : ℝ}
    (hc : IntervalIntegrable c volume 0 1)
    (hc0 : ∀ x ∈ Icc 0 1, 0 ≤ c x) (hu : 0 ≤ u)
    (hm : (∫ x in (0:ℝ)..(2/3), c x) = 2/3*u)
    (hv : TailCoordinates.mass c = v) (hη : 0 ≤ η) :
    let A := Head.headA f
    let T := Head.headT c f u v
    (∫ x in (0:ℝ)..1, profileSupport c f η b κ x) =
      (∫ x in (0:ℝ)..(2/3), c x*Support.reference (A x) (T x)) -
      (∫ x in (0:ℝ)..(2/3), c x*(Support.reference (A x) (T x)-κ*Support.value η b (A x) (T x))) +
      κ*(3/4)*(∫ x in (2/3:ℝ)..1, c x*max (TailCoordinates.signedGain c u x) 0) := by
  intro A T
  let V := fun x => Support.value η b (A x) (T x)
  let tail := fun x => max (TailCoordinates.signedGain c u x) 0
  have hL : (0:ℝ) ≤ 2/3 := by norm_num
  have hR : (2/3:ℝ) ≤ 1 := by norm_num
  have hcH := hc.mono_set (show uIcc 0 (2/3:ℝ) ⊆ uIcc 0 1 by
    rw [uIcc_of_le hL, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hR)
  have hcT := hc.mono_set (show uIcc (2/3:ℝ) 1 ⊆ uIcc 0 1 by
    rw [uIcc_of_le hR,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hL le_rfl)
  have ha : ContinuousOn A (uIcc 0 (2/3)) :=
    continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have ht : ContinuousOn T (uIcc 0 (2/3)) := continuousOn_const.sub
    (continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval' hcH left_mem_uIcc))
  have hV : ContinuousOn V (uIcc 0 (2/3)) := by unfold V Support.value; fun_prop
  have hti : ContinuousOn tail (uIcc (2/3:ℝ) 1) := by
    rw [uIcc_of_le hR]
    have hg : ContinuousOn (TailCoordinates.signedGain c u) (Icc (2/3:ℝ) 1) :=
      (TailCoordinates.signedGain_order hu hcT (fun x hx => hc0 x ⟨hL.trans hx.1,hx.2⟩)).1
    exact hg.sup continuousOn_const
  let F := profileSupport c f η b κ
  let hd := fun x => c x*(κ*V x)
  let tl := fun x => (κ*(3/4))*(c x*tail x)
  have hdi : IntervalIntegrable hd volume 0 (2/3) :=
    hcH.mul_continuousOn (continuousOn_const.mul hV)
  have tli : IntervalIntegrable tl volume (2/3) 1 :=
    (hcT.mul_continuousOn hti).const_mul _
  have ph (x : ℝ) (hx : x ∈ Icc 0 (2/3)) : F x = hd x :=
    on_head hc hm hv hx
  have pt (x : ℝ) (hx : x ∈ Ioc (2/3:ℝ) 1) : F x = tl x := by
    change profileSupport c f η b κ x = _
    rw [on_tail hc hm hx,row_zero hη]
    have hp : max ((3/4)*TailCoordinates.signedGain c u x) 0 =
        (3/4)*max (TailCoordinates.signedGain c u x) 0 := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4),mul_zero]
    rw [hp]
    dsimp [tl,tail]
    ring
  have hiF : IntervalIntegrable F volume 0 (2/3) := hdi.congr (by
    intro x hx
    exact (ph x (by simpa only [uIcc_of_le hL] using (uIoc_subset_uIcc hx))).symm)
  have tiF : IntervalIntegrable F volume (2/3) 1 := tli.congr (by
    intro x hx
    exact (pt x (by rwa [uIoc_of_le hR] at hx)).symm)
  change (∫ x in (0:ℝ)..1, F x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hiF tiF,
    intervalIntegral.integral_congr_Ioo_of_le hL (fun x hx => ph x ⟨hx.1.le,hx.2.le⟩),
    intervalIntegral.integral_congr_Ioo_of_le hR (fun x hx => pt x ⟨hx.1,hx.2.le⟩)]
  change (∫ x in (0:ℝ)..(2/3), hd x)+(∫ x in (2/3:ℝ)..1, κ*(3/4)*(c x*tail x)) = _
  rw [intervalIntegral.integral_const_mul (κ*(3/4))]
  exact congrArg₂ (· + ·) (Head.scaled_reference_decomposition hcH f u v η b κ) rfl

/-- The finite-scale step profile entering the tracker's continuum support.
Dropping the tail factor gives the one-sided bound used in the cube reduction. -/
theorem continuum_support_bound {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ)
    (ha : ∀ i, a i ∈ Icc (1/4:ℝ) 4) {f η b κ : ℝ}
    (hη : 0 ≤ η) (hκ : κ ≤ 1) :
    let c := ScaleIntegrals.stepProfile a
    let u := (3/2)*(∫ x in (0:ℝ)..(2/3), c x)
    let v := TailCoordinates.mass c
    let A := Head.headA f
    let T := Head.headT c f u v
    (∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport a f η b κ x) ≤
      (∫ x in (0:ℝ)..(2/3), c x*Support.reference (A x) (T x)) -
      (∫ x in (0:ℝ)..(2/3), c x*(Support.reference (A x) (T x)-κ*Support.value η b (A x) (T x))) +
      (3/4)*(∫ x in (2/3:ℝ)..1, c x*max (TailCoordinates.signedGain c u x) 0) := by
  intro c u v A T
  obtain ⟨_,hi,hr⟩ := step_regular hK a ha
  have hn (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ c x := by linarith [(hr x hx).1]
  have hmean : (∫ x in (0:ℝ)..(2/3), c x) = 2/3*u := by dsimp [u]; ring
  have hu : 0 ≤ u := mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num)
    (fun x hx => hn x ⟨hx.1, hx.2.trans (by norm_num)⟩))
  have split := profile_split hi hn hu hmean (rfl : TailCoordinates.mass c = v) (f:=f) (b:=b) (κ:=κ) hη
  have ht := intervalIntegral.integral_nonneg (by norm_num : (2/3:ℝ) ≤ 1)
    (fun x hx => mul_nonneg (hn x ⟨(by norm_num : (0:ℝ) ≤ 2/3).trans hx.1,hx.2⟩)
      (le_max_right (TailCoordinates.signedGain c u x) 0)) (μ := volume)
  apply le_trans (le_of_eq split)
  linarith only [mul_le_mul_of_nonneg_right hκ ht]

end Feedback.PhysicalSupportSplit






