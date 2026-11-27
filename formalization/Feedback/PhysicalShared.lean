import Feedback.TimeSupport
import Feedback.PhysicalCoefficients
import Feedback.PhysicalTracking
import Feedback.ScaleTimeMeasurable

/-! The support comparison for the actual paper clock. The branch and
discretization errors are kept separate until after averaging over time.
Observation choices can be arbitrary measurable functions of their time. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun
open TimeSupport WeightedTest

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

abbrev ReferenceOutputs [Nonempty (Fin n)] :=
  ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
    EndpointSaddle (1/5) z.R (base z.R q) (gap z.C q)

def ReferenceFails [Nonempty (Fin m)] [Nonempty (Fin n)] (second : ReferenceOutputs c z) : Prop :=
  ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
    threshold s < psi (1/5) (rowRegret z.R q (second i).y) (colRegret z.C q (second i).y)

def physicalWeight [Nonempty (Fin n)] (second : ReferenceOutputs c z) (τ : ℝ) : ℝ :=
  dualWeight (1/5) (second (TimeSupport.cell c τ)).π

def physicalRawBank (pick : ℝ → Fin n) (τ : ℝ) : ℝ :=
  (∑ i : Fin c.K, columnIntegral (payoffScale s) (paperRate i.val) τ c.S
    (physicalU c z i τ) (physicalV c z i τ) (heldSlope c z) pick
    (base z.R (z.sourceRow c τ)) (base z.C (z.sourceRow c τ)))/c.K

def physicalTrackingCost (τ : ℝ) : ℝ :=
  (∑ i : Fin c.K, |Bidirectional.backward (paperRate i.val) c.S (heldSlope c z) τ -
    paperBranch c z i.val τ|)/c.K

def physicalContinuum [Nonempty (Fin n)] (second : ReferenceOutputs c z) (τ : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ScaleIntegrals.continuumSupport
    (fun i : Fin c.K => paperBranch c z i.val τ)
    (paperGateFactor (paperBranch c z (paperBuffer c) τ))
    (physicalWeight c z second τ) (threshold s) (payoffScale s) x

private theorem threshold_small (hs : 0 < s) (hs' : s ≤ 1/5) : threshold s ∈ Icc 0 (1/5) := by
  have hd : 0 < 1-s := by linarith
  exact ⟨div_nonneg (by positivity) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩

private theorem physicalBranch_box (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin c.K) : paperBranch c z i.val τ ∈ Icc 0 4 := by
  have h := paperBranch_range c z hs hs' i.val hτ
  exact ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans h.1, h.2⟩

private theorem physicalGate_box (τ : ℝ) :
    paperGateFactor (paperBranch c z (paperBuffer c) τ) ∈ Icc 0 2 := by
  have h := paperGateFactor_range (paperBranch c z (paperBuffer c) τ)
  exact ⟨zero_le_one.trans h.1,h.2.trans (by norm_num)⟩

variable [Nonempty (Fin m)] [Nonempty (Fin n)]

/-- Fixed source time in the real run, both signs of the column coefficient.
The source weight from the second saddle is unchanged in the scale integral. -/
theorem physical_continuum_source (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (second : ReferenceOutputs c z) (failed : ReferenceFails c z second)
    (pick : ℝ → Fin n) (hpick : Measurable pick) {τ : ℝ} (hτ : τ ∈ Icc 0 c.S) :
    physicalRawBank c z pick τ ≤ physicalContinuum c z second τ + 297/(c.K:ℝ) +
      6*physicalTrackingCost c z τ := by
  let A (i : Fin c.K) := paperBranch c z i.val τ
  let f := paperGateFactor (paperBranch c z (paperBuffer c) τ)
  let η := physicalWeight c z second τ
  let d := ScaleIntegrals.discreteSupport (2*c.K/3) A f η (threshold s) (payoffScale s)
  have hs₀ : 0 < s := by linarith
  have hη : η ∈ Icc (1/5) (4/5) :=
    ((source_halfplanes_of_failed_second c z hs₀ hs' second failed).2 τ).1
  have hb := threshold_small hs₀ hs'
  have hκ := payoffScale_bounds hs hs'
  have hE := ScaleIntegrals.support_average_error c.K_pos
    (H := 2*c.K/3) (by cases c <;> decide) A (physicalBranch_box c z hs hs' hτ.1)
    (physicalGate_box c z τ) (η:=η) (by linarith [hη.1]) (by linarith [hη.2])
    hb.1 (hb.2.trans hη.1) (by linarith [hb.2,hη.2]) ⟨hκ.1.le,hκ.2⟩
  change |(∑ i, d i)/(c.K:ℝ) - physicalContinuum c z second τ| ≤ 297/(c.K:ℝ) at hE
  have h := paper_frozen_support c z hs hs' second failed pick hpick τ hτ.2 A
    (fun i => physicalU c z i τ) (fun i => physicalV c z i τ)
    (physical_reference_le_six c z hs hs' τ hτ.1)
  dsimp only at h
  change _ ≤ (∑ i : Fin c.K, paperBranch c z i.val τ *
    (payoffScale s * Support.value η (threshold s) (physicalU c z i τ) (physicalV c z i τ))) +
    6*∑ i : Fin c.K, |Bidirectional.backward (paperRate i.val) c.S (heldSlope c z) τ - A i| at h
  simp_rw [physical_discrete_support] at h
  have hh := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) c.K)
  rw [add_div,mul_div_assoc] at hh
  change physicalRawBank c z pick τ ≤ (∑ i, d i)/(c.K:ℝ) + 6*physicalTrackingCost c z τ at hh
  linarith only [hh, (abs_le.mp hE).2]

omit [Nonempty (Fin m)] [Nonempty (Fin n)] in
theorem physical_rawBank_integrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (pick : ℝ → Fin n)
    (hpick : Measurable pick) : IntervalIntegrable (physicalRawBank c z pick) volume 0 c.S := by
  let F (i : Fin c.K) (τ : ℝ) := columnIntegral (payoffScale s) (paperRate i.val) τ c.S
    (physicalU c z i τ) (physicalV c z i τ) (heldSlope c z) pick
    (base z.R (z.sourceRow c τ)) (base z.C (z.sourceRow c τ))
  have hF (i : Fin c.K) : IntervalIntegrable (F i) volume 0 c.S := by
    have hu := physicalU_continuous c z hs hs' i
    have hv := physicalV_continuous c z hs hs' i
    obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr c.S_pos.le)
      (hu.abs.add hv.abs).continuousOn
    exact columnIntegral_integrable c z hs hs' hu.measurable hv.measurable
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun t ht => hx ht) pick hpick _ (paperRate_pos _).le
  change IntervalIntegrable (fun τ => (∑ i, F i τ)/(c.K:ℝ)) volume 0 c.S
  apply IntervalIntegrable.div_const
  simpa only [← Finset.sum_apply] using
    IntervalIntegrable.sum (Finset.univ : Finset (Fin c.K)) (fun i _ => hF i)

theorem physical_continuum_integrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (second : ReferenceOutputs c z) (failed : ReferenceFails c z second) :
    IntervalIntegrable (physicalContinuum c z second) volume 0 c.S := by
  have hw := source_halfplanes_of_failed_second c z (by linarith) hs' second failed
  have hb := threshold_small (by linarith : 0 < s) hs'
  have hκ := payoffScale_bounds hs hs'
  exact ScaleIntegrals.continuum_intervalIntegrable c.K_pos (H:=2*c.K/3) (by cases c <;> decide)
    c.S_pos.le (fun i => (paperBranch_continuous c z hs hs' i.val).measurable)
    (paperGateFactor_lipschitz.continuous.comp (paperBranch_continuous c z hs hs' _)).measurable
    hw.1 (fun i _ ht => physicalBranch_box c z hs hs' ht.1 i)
    (fun t _ => physicalGate_box c z t) (fun t _ => by
      have hη : physicalWeight c z second t ∈ Icc (1/5) (4/5) := (hw.2 t).1
      exact ⟨by linarith [hη.1], by linarith [hη.2], hb.2.trans hη.1, by linarith [hb.2,hη.2]⟩)
    hb.1 ⟨hκ.1.le,hκ.2⟩

/-- The true raw payoffs after Step 3, averaged over source time, are controlled
by the continuum-scale support of the actual second-LP weights. The three
error terms cover the time reversal and the K scale cells on the paper clock. -/
theorem physical_shared_mean (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (second : ReferenceOutputs c z) (failed : ReferenceFails c z second)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (physicalRawBank c z pick) ≤ timeMean c.S (physicalContinuum c z second) +
      132*ErrorLedger.rootTerm c + 24*ErrorLedger.h₀ c + 297/(c.K:ℝ) := by
  let D (i : Fin c.K) (t : ℝ) := |Bidirectional.backward (paperRate i.val) c.S (heldSlope c z) t -
    paperBranch c z i.val t|
  have hD (i : Fin c.K) : Continuous (D i) :=
    ((Bidirectional.backward_continuous _ _ (heldSlope_intervalIntegrable c z hs hs')).sub
      (paperBranch_continuous c z hs hs' i.val)).abs
  have hd : IntervalIntegrable (physicalTrackingCost c z) volume 0 c.S := by
    change IntervalIntegrable (fun t => (∑ i, D i t)/(c.K:ℝ)) volume 0 c.S
    exact ((continuous_finsetSum _ (fun i _ => hD i)).div_const _).intervalIntegrable _ _
  have hc := physical_continuum_integrable c z hs hs' second failed
  let e : ℝ := 297/(c.K:ℝ)
  have he : timeMean c.S (fun t => physicalContinuum c z second t + e) =
      timeMean c.S (physicalContinuum c z second) + e := by
    simp only [timeMean,intervalIntegral.integral_add hc intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,add_div]
    rw [mul_div_cancel_left₀ _ c.S_pos.ne']
  have h0 : timeMean c.S (fun _ => (0:ℝ)) = 0 := by simp [timeMean]
  have hmean := mean_comparison c.S_pos (physical_rawBank_integrable c z hs hs' pick hpick)
    (hc.add (intervalIntegrable_const (c:=e))) (intervalIntegrable_const (c:=(0:ℝ))) hd
    (fun t ht => by
      simpa only [sub_zero] using physical_continuum_source c z hs hs' second failed pick hpick ht)
  rw [he,h0,sub_zero] at hmean
  have cost : timeMean c.S (physicalTrackingCost c z) ≤ 22*ErrorLedger.rootTerm c +
      4*ErrorLedger.h₀ c := by
    change timeMean c.S (fun t => (∑ i, D i t)/c.K) ≤ _
    rw [mean_scale_average D (fun i => (hD i).intervalIntegrable 0 c.S)]
    exact paper_backward_tracking c z hs hs'
  dsimp only [e] at hmean
  linarith only [hmean,cost]

end Feedback.MatrixRun
