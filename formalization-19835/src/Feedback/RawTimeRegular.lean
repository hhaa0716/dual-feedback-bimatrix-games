import Feedback.RawFixed

/-! All observation-time terms used in the averaged preprocessing inequality
are integrable on the physical time interval, for any measurable future column. -/
open MeasureTheory Set
open scoped Interval
noncomputable section
namespace Feedback

private theorem continuous_window {S : ℝ} {f : ℝ → ℝ} (h : Continuous f) :
    WindowBound S f := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable,⟨max 0 C,le_max_left _ _,fun t ht =>
    (hC t ht).trans (le_max_right _ _)⟩⟩

namespace MatrixRun
variable {m n : ℕ} [Nonempty (Fin n)] {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Joint regularity for applying the integrated observation inequality.
The second and third terms may use a selector unrelated to source time. -/
theorem raw_time_regular (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    IntervalIntegrable (rawVolterraIntegrand c z (momentGate c z) pick) volume 0 c.S ∧
    IntervalIntegrable (fun t => rawRowBeforeSwap c z t (pick t)) volume 0 c.S ∧
    IntervalIntegrable (fun t => rawColBeforeSwap c z t (pick t)) volume 0 c.S ∧
    IntervalIntegrable (fun t => rawAnchorRemainder c z t (pick t)) volume 0 c.S ∧
    IntervalIntegrable (fun t => rawInitialRemainder c z t (pick t)) volume 0 c.S ∧
    IntervalIntegrable (fun t => rawAnchorCoefficient c z t * scaledMaximum c z t) volume 0 c.S ∧
    IntervalIntegrable (sourceProjection c z (momentGate c z) (maxSourceWeight c z)) volume 0 c.S ∧
    IntervalIntegrable (paperSourceMass c z) volume 0 c.S ∧
    IntervalIntegrable (paperSourceSlopeMass c z) volume 0 c.S := by
  let P := sourceProjection c z (momentGate c z)
  have proj {f : ℝ → ℝ} (hf : WindowBound c.S f) : WindowBound c.S (P f) :=
    sourceProjection_regular c z hs hs' _ (momentGate_measurable c z hs hs')
      (momentGate_range c z) hf
  have gA (k : Fin c.K) : Continuous (fun t => momentGate c z k t * paperBranch c z k.val t) :=
    (momentGate_continuous c z hs hs' k).mul (paperBranch_continuous c z hs hs' k.val)
  have L : WindowBound c.S (paperFirstMoment c z) :=
    continuous_window ((continuous_finsetSum _ fun k _ => gA k).div_const _)
  have ha : WindowBound c.S (heldSlope c z) :=
    ⟨heldSlope_measurable c z,⟨4,by norm_num,fun t _ =>
      (abs_of_nonneg (heldSlope_range c z hs hs' t).1).le.trans (heldSlope_range c z hs hs' t).2⟩⟩
  have hco : WindowBound c.S (rawAnchorCoefficient c z) := ha.mul L
  have hM := maxSourceWeight_regular c z hs hs'
  have M : WindowBound c.S (maxSourceWeight c z) :=
    ⟨hM.1,⟨4,by norm_num,fun t ht => (abs_of_nonneg (hM.2.1 t ht).1).le.trans (hM.2.1 t ht).2⟩⟩
  have sl : WindowBound c.S (paperSourceSlopeMass c z) := proj ha
  have mass : WindowBound c.S (paperSourceMass c z) := by
    have he : paperSourceMass c z = P (fun _ => 1) := by
      funext t
      simp only [P,sourceProjection,runKernel,paperSourceMass,paperRate,mul_one]
    rw [he]
    exact proj (WindowBound.const 1)
  have kappa : WindowBound c.S (fun _ => payoffScale s) := WindowBound.const _
  have rr (j : Fin n) := held_payoff_regular c z (by linarith : 0 < s) (by linarith : s ≤ 1/2)
    _ (fun i => z.Runit i j)
  have rc (j : Fin n) := causal_payoff_regular c z (by linarith : 0 < s) (by linarith : s ≤ 1/2)
    _ (fun i => z.Runit i j)
  have cc (j : Fin n) := causal_payoff_regular c z (by linarith : 0 < s) (by linarith : s ≤ 1/2)
    _ (fun i => z.Cunit i j)
  have hi (j : Fin n) : Continuous (initialTransient c z (fun i => z.C i j)) := by
    unfold initialTransient
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro k _
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have X (j) : WindowBound c.S (fun t => rawRowBeforeSwap c z t j) :=
    kappa.mul ((proj (rr j)).sub (proj (rc j)))
  have Y (j) : WindowBound c.S (fun t => rawColBeforeSwap c z t j) :=
    kappa.mul ((hco.mul (cc j)).sub (proj (ha.mul (cc j))))
  have anch (j) : WindowBound c.S (fun t => rawAnchorRemainder c z t j) :=
    (hco.sub sl).mul (WindowBound.const _)
  have initial (j) : WindowBound c.S (fun t => rawInitialRemainder c z t j) :=
    (hco.mul kappa).mul (continuous_window (hi j))
  have raw (j : Fin n) := proj (raw_score_regular c z hs hs' j)
  refine ⟨(WindowBound.select pick hpick _ raw).interval c.S_pos.le,
    (WindowBound.select pick hpick _ X).interval c.S_pos.le,
    (WindowBound.select pick hpick _ Y).interval c.S_pos.le,
    (WindowBound.select pick hpick _ anch).interval c.S_pos.le,
    (WindowBound.select pick hpick _ initial).interval c.S_pos.le,
    ?_, (proj M).interval c.S_pos.le, mass.interval c.S_pos.le, sl.interval c.S_pos.le⟩
  have he (t : ℝ) : rawAnchorCoefficient c z t * scaledMaximum c z t =
      maxSourceWeight c z t * paperFirstMoment c z t := by
    unfold rawAnchorCoefficient maxSourceWeight scaledMaximum
    ring
  simpa only [he] using (M.mul L).interval c.S_pos.le

end MatrixRun
end Feedback

