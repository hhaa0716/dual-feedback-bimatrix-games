import Feedback.TailCoordinates
import Feedback.ScaleIntegrals
import Feedback.PaperMomentFilter

/-! Tail reduction for the actual finite grid of filtered slopes. -/
noncomputable section
namespace Feedback.TailCoordinates
open MeasureTheory Set

theorem stepProfile_range {K : ℕ} (hK : 0 < K) {A : Fin K → ℝ}
    (hA : ∀ i, A i ∈ Icc (1/4:ℝ) 4) :
    Measurable (ScaleIntegrals.stepProfile A) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ScaleIntegrals.stepProfile A x ∈ Icc (1/4:ℝ) 4 := by
  constructor
  · exact (measurable_from_nat (f := fun k => ScaleIntegrals.extendByZero A (k-1))).comp
      ((measurable_id.mul_const (K:ℝ)).nat_ceil)
  intro x hx
  have hmul : x*(K:ℝ) ≤ (K:ℝ) := (mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg K)).trans_eq
    (one_mul (K:ℝ))
  have hceil : ⌈x*K⌉₊ ≤ K := Nat.ceil_le.mpr hmul
  have hj : ⌈x*K⌉₊-1 < K := by omega
  simpa [ScaleIntegrals.stepProfile, ScaleIntegrals.extendByZero, hj] using hA ⟨_,hj⟩

def headMean (c : ℝ → ℝ) : ℝ := (3/2)*(∫ t in (0:ℝ)..(2/3:ℝ), c t)

private theorem mean_range {b : ℝ} (hb : 0 < b) {c : ℝ → ℝ} (hc : Measurable c)
    (hr : ∀ x ∈ Icc 0 b, c x ∈ Icc (1/4:ℝ) 4) :
    (∫ t in (0:ℝ)..b, c t)/b ∈ Icc (1/4:ℝ) 4 := by
  have hi : IntervalIntegrable c volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top hc.aestronglyMeasurable 4
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc 0 b := ⟨ht.1.le,ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) (hr t ht').1)]
    exact (hr t ht').2
  have hl := intervalIntegral.integral_mono_on hb.le (f := fun _ => (1/4:ℝ))
    intervalIntegrable_const hi (fun t ht => (hr t ht).1)
  have hu := intervalIntegral.integral_mono_on hb.le (g := fun _ => (4:ℝ))
    hi intervalIntegrable_const (fun t ht => (hr t ht).2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl hu
  exact ⟨(le_div_iff₀ hb).mpr (by linarith), (div_le_iff₀ hb).mpr (by linarith)⟩

/-- Both physical means of a bounded scale profile lie in the certificate cube. -/
theorem physical_means_range {c : ℝ → ℝ} (hc : Measurable c)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, c x ∈ Icc (1/4:ℝ) 4) :
    headMean c ∈ Icc (1/4:ℝ) 4 ∧ mass c ∈ Icc (1/4:ℝ) 4 := by
  have hhead := mean_range (show (0:ℝ)<2/3 by norm_num) hc
    (fun x hx => hr x ⟨hx.1,hx.2.trans (by norm_num)⟩)
  have htail := mean_range zero_lt_one (hc.comp TailChangeVar.measurable_ofUnit)
    (fun x hx => hr _ ⟨(by norm_num : (0:ℝ) ≤ 2/3).trans (TailChangeVar.ofUnit_mem hx).1,
      (TailChangeVar.ofUnit_mem hx).2⟩)
  rw [mass_eq]
  constructor
  · unfold headMean
    convert hhead using 1
    ring
  · simpa only [Function.comp_apply,div_one] using htail

/-- Appendix C.5 in one statement for the actual physical cell profile.
The head mean and the weighted tail mean are computed from that grid. -/
theorem finite_reduction {K : ℕ} (hK : 0 < K) {A : Fin K → ℝ}
    (hA : ∀ i, A i ∈ Icc (1/4:ℝ) 4) {z : ℝ} (hz : z ∈ Icc (1/4:ℝ) 4) :
    let c := ScaleIntegrals.stepProfile A
    let u := headMean c
    let v := mass c
    let d := max (v-u) 0
    let y := d/(4*v)
    3/4*(∫ t in (2/3:ℝ)..1, c t*max (signedGain c u t) 0) +
      (∫ t in (2/3:ℝ)..1, paperTailDensity t*TailCurvature.phi z (c t)) ≤
        TailCurvature.phi z v/2 +
        d^2*((1+y)^2+(1-4*y)*(1+tailK y TailCurvature.gamma))/
          (64*tailDen y (tailK y TailCurvature.gamma)) := by
  obtain ⟨hm,hr⟩ := stepProfile_range hK hA
  exact physical_reduction hz (physical_means_range hm hr).1 hm
    (fun t ht => hr t ⟨(by norm_num : (0:ℝ) ≤ 2/3).trans ht.1,ht.2⟩)

end Feedback.TailCoordinates

namespace Feedback.MatrixRun
open MeasureTheory Set TailCoordinates

/-- Physical tail bound at every nonnegative source time of the matrix run.
All cell slopes and the buffer value are evaluated on that very run. -/
theorem paper_tail_reduction {m n : ℕ} {s value : ℝ} (clock : Clock)
    (run : MatrixRun m n clock.K clock.T (clock.D m) clock.h s value)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {t : ℝ} (ht : 0 ≤ t) :
    let c := ScaleIntegrals.stepProfile (fun i : Fin clock.K => paperBranch clock run i.val t)
    let z := paperBranch clock run (paperBuffer clock) t
    let u := headMean c
    let v := mass c
    let d := max (v-u) 0
    let y := d/(4*v)
    3/4*(∫ ξ in (2/3:ℝ)..1, c ξ*max (signedGain c u ξ) 0) +
      (∫ ξ in (2/3:ℝ)..1, paperTailDensity ξ*TailCurvature.phi z (c ξ)) ≤
        TailCurvature.phi z v/2 +
        d^2*((1+y)^2+(1-4*y)*(1+tailK y TailCurvature.gamma))/
          (64*tailDen y (tailK y TailCurvature.gamma)) :=
  finite_reduction clock.K_pos (fun i => paperBranch_range clock run hs hs' i.val ht)
    (paperBranch_range clock run hs hs' (paperBuffer clock) ht)

end Feedback.MatrixRun
