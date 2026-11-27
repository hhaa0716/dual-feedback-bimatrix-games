import Feedback.RawMaxTransfer
import Feedback.PaperMoments
import Feedback.PhysicalTracking
import Feedback.RawSignal
import Feedback.RawSourceSwap

/-! The maximum payoff in the separated inequality is a bounded scalar field
h(v)=a(v) M₂(v). The conclusion applies to that field for either clock. -/
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.MatrixRun
noncomputable section

variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

private theorem gate_change_from_source (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (k : Fin c.K) {v t : ℝ} (hv : v ∈ Icc 0 c.S) (ht : t ∈ Icc v c.S) :
    momentGate c z k t - momentGate c z k v ≤
       gateDerivativeBound c k (paperRate (paperBuffer c)) * (t-v) := by
  let g := momentGate c z k
  let D := gateDerivativeBound c k (paperRate (paperBuffer c))
  have hb := (paperBranch_regular c z hs hs' (paperBuffer c)).1
  have hg : AbsolutelyContinuousOnInterval g 0 c.S := paperGate_ac c k hb
  have hd := paperGate_deriv_bound c k c.S_pos (paperRate_pos (paperBuffer c)).le hb
    (paperBranch_deriv_bound c z hs hs' (paperBuffer c))
  have hsub : uIcc v t ⊆ uIcc 0 c.S := by
    rw [uIcc_of_le ht.1,uIcc_of_le c.S_pos.le]
    exact Icc_subset_Icc hv.1 ht.2
  have heq := (hg.mono hsub).integral_deriv_eq_sub
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := v) (b := t) (f := deriv g) (C := D) (by
      filter_upwards [hd] with u hu hm
      simpa only [g,momentGate,D,Real.norm_eq_abs] using hu (hsub (uIoc_subset_uIcc hm)))
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  exact (le_abs_self _).trans hh

/-- Step 3, the gate shift and backward-to-forward replacement, with the
actual filtered slope, actual gate, and the tracking estimate for this run. -/
theorem paper_max_source_transfer (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (h : ℝ → ℝ) (hh : IntervalIntegrable h volume 0 c.S)
    (hr : ∀ v ∈ Icc 0 c.S, h v ∈ Icc 0 4) :
    (∑ k : Fin c.K, timeMean c.S (fun v => h v * ∫ t in v..c.S,
      impulse (paperRate k.val) v t * (heldSlope c z t * momentGate c z k t))) / c.K ≤
      (∑ k : Fin c.K, timeMean c.S (fun v =>
        h v * (momentGate c z k v * paperBranch c z k.val v))) / c.K +
      48*ErrorLedger.h₁ + 264*ErrorLedger.rootTerm c + 48*ErrorLedger.h₀ c := by
  let D (k : Fin c.K) := gateDerivativeBound c k (paperRate (paperBuffer c))
  have hD (k : Fin c.K) : 0 ≤ D k := by
    unfold D gateDerivativeBound
    split_ifs
    · exact mul_nonneg (by norm_num) (paperRate_pos _).le
    · exact le_rfl
  have hrat (k : Fin c.K) : D k / paperRate k.val ≤ 3*ErrorLedger.h₁ := by
    by_cases hk : k.val < 2*c.K/3
    · simp only [D,gateDerivativeBound,if_pos hk,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (paperRate_buffer_ratio c k hk) (by norm_num)
    · simp [D,gateDerivativeBound,hk,ErrorLedger.h₁]
  have hx := RawMaxTransfer.mean_transfer c.K_pos c.S_pos (heldSlope c z) h (momentGate c z)
    (fun k => paperBranch c z k.val) (fun k => paperRate k.val) D
    (heldSlope_intervalIntegrable c z hs hs') hh (fun v _ => heldSlope_range c z hs hs' v) hr
    (momentGate_continuous c z hs hs') (fun k t _ => momentGate_range c z k t)
    (fun k => paperBranch_continuous c z hs hs' k.val) (fun k => paperRate_pos k.val)
    hD hrat (fun k _ hv _ ht => gate_change_from_source c z hs hs' k hv ht)
    (fun k => Bidirectional.backward (paperRate k.val) c.S (heldSlope c z))
    (fun k => Bidirectional.backward_continuous _ _ (heldSlope_intervalIntegrable c z hs hs'))
    (fun _ _ => rfl) (paper_backward_tracking c z hs hs')
  linarith only [hx]

variable [Nonempty (Fin n)]

/-- The slope times the best scaled column payoff of the actual continuous
center, sampled at the source, before gate freezing. -/
def maxSourceWeight (v : ℝ) : ℝ :=
  heldSlope c z v * (payoffScale s * WeightedTest.top (WeightedTest.base z.C (physicalCenter c z v)))

theorem maxSourceWeight_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Measurable (maxSourceWeight c z) ∧
    (∀ v ∈ Icc 0 c.S, maxSourceWeight c z v ∈ Icc 0 4) ∧
    IntervalIntegrable (maxSourceWeight c z) volume 0 c.S := by
  have hmeas : Measurable (fun t => WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t))) := by
    have hf := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin n))) Finset.univ_nonempty
      (fun j _ => physicalBase_measurable c z z.C j)
    convert hf using 1
    funext t
    exact (Finset.sup'_apply Finset.univ_nonempty (fun j t => WeightedTest.base z.C
      (physicalCenter c z t) j) t).symm
  have hm : Measurable (maxSourceWeight c z) := (heldSlope_measurable c z).mul (hmeas.const_mul _)
  have hr (v : ℝ) (hv : v ∈ Icc 0 c.S) : maxSourceWeight c z v ∈ Icc 0 4 := by
    have hx : isRowMix (physicalCenter c z v) := rowMix_anchor c.K_pos z.anchorMix
      (fun k => z.continuousBranch_mix c (by linarith) (by linarith) k.val k.isLt
        (physicalIndex c v) (cellFraction_mem c hv).1)
    obtain ⟨j,hj⟩ := WeightedTest.top_attained (WeightedTest.base z.C (physicalCenter c z v))
    have hcol := rowPay_bounds _ _ hx (fun i => z.Cunit i j)
    have hk := payoffScale_bounds hs hs'
    have ha := heldSlope_range c z hs hs' v
    rw [maxSourceWeight,hj]
    exact ⟨mul_nonneg ha.1 (mul_nonneg hk.1.le hcol.1),
      (mul_le_of_le_one_right ha.1 ((mul_le_of_le_one_right hk.1.le hcol.2).trans hk.2)).trans ha.2⟩
  refine ⟨hm,hr,?_⟩
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le c.S_pos.le).mpr
  apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 4
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 c.S) measurableSet_Ioc] with v hv
  have hh := hr v (Ioc_subset_Icc_self hv)
  simpa only [Real.norm_eq_abs,abs_of_nonneg hh.1] using hh.2

/-- The full double integral of the actual maximum-payoff term is bounded
by its single-time, forward-filter replacement with the published costs. -/
theorem paper_max_transfer (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    timeMean c.S (fun t => ∫ v in Ioc 0 t, feedbackKernel (heldSlope c z) (momentGate c z)
      (fun k => paperRate k.val) t v * maxSourceWeight c z v) ≤
      (∑ k : Fin c.K, timeMean c.S (fun v => maxSourceWeight c z v *
        (momentGate c z k v * paperBranch c z k.val v))) / c.K +
      48*ErrorLedger.h₁ + 264*ErrorLedger.rootTerm c + 48*ErrorLedger.h₀ c := by
  obtain ⟨hm,hr,hi⟩ := maxSourceWeight_regular c z hs hs'
  rw [runKernel_freeze_reorder c.S_pos (heldSlope c z) (maxSourceWeight c z)
    (momentGate c z) (fun k => paperRate k.val) (heldSlope_measurable c z) hm
    (momentGate_measurable c z hs hs') (heldSlope_range c z hs hs') (momentGate_range c z)
    (fun v hv => by simpa only [abs_of_nonneg (hr v hv).1] using (hr v hv).2)
    (fun k => (paperRate_pos _).le)]
  exact paper_max_source_transfer c z hs hs' _ hi hr

/-- The filtered maximum-payoff contribution is the time average of the
physical multiplier times precisely the first gate-weighted moment. -/
theorem paper_max_forward_average (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    timeMean c.S (fun v => maxSourceWeight c z v * paperFirstMoment c z v) =
      (∑ k : Fin c.K, timeMean c.S (fun v => maxSourceWeight c z v *
        (momentGate c z k v * paperBranch c z k.val v))) / c.K := by
  have hh := (maxSourceWeight_regular c z hs hs').2.2
  let f (k : Fin c.K) (v : ℝ) := maxSourceWeight c z v *
        (momentGate c z k v * paperBranch c z k.val v)
  have hi (k : Fin c.K) : IntervalIntegrable (f k) volume 0 c.S :=
    hh.mul_continuousOn ((momentGate_continuous c z hs hs' k).mul
      (paperBranch_continuous c z hs hs' k.val)).continuousOn
  have ident (v : ℝ) : maxSourceWeight c z v * paperFirstMoment c z v =
      (∑ k, f k v) / c.K := by
    unfold paperFirstMoment f
    rw [← Finset.mul_sum]
    ring
  simp only [timeMean,ident]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun k _ => hi k),
    ← Finset.sum_div]
  ring

/-- The source-reordered comparison in the form of a single time mean.
Its coefficient is the instantaneous slope times the first gate moment. -/
theorem paper_max_transfer_to_firstMoment (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    timeMean c.S (fun t => ∫ v in Ioc 0 t, feedbackKernel (heldSlope c z) (momentGate c z)
      (fun k => paperRate k.val) t v * maxSourceWeight c z v) ≤
    timeMean c.S (fun t => (heldSlope c z t * paperFirstMoment c z t) *
      (payoffScale s * WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t)))) +
      48*ErrorLedger.h₁ + 264*ErrorLedger.rootTerm c + 48*ErrorLedger.h₀ c := by
  have hm := paper_max_transfer c z hs hs'
  rw [← paper_max_forward_average c z hs hs'] at hm
  have he (t : ℝ) : maxSourceWeight c z t * paperFirstMoment c z t =
      (heldSlope c z t * paperFirstMoment c z t) *
        (payoffScale s * WeightedTest.top (WeightedTest.base z.C (physicalCenter c z t))) := by
    unfold maxSourceWeight
    ring
  simpa only [he] using hm

end
end Feedback.MatrixRun

