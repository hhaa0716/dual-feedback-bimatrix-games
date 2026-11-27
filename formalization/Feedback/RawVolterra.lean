import Feedback.Realized
import Feedback.FutureColumn
import Feedback.SourceMass
import Feedback.RawSignal
import Feedback.RawIntegral

/-! The two-time Volterra comparison on a single finite matrix trajectory.
Observation time is the first argument of the causal kernel; source time is
the second. In particular, the source always uses the actual held first-LP
dual, even when the tested column is chosen at a later observation. -/

noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun

variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Appendix C's actual two-time kernel with the realized slope and
the geometric rates of the given paper clock. -/
def runKernel (g : Fin c.K → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  feedbackKernel (heldSlope c z) g (fun k => (1/64:ℝ)^k.val)

def sourceMass (g : Fin c.K → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, runKernel c z g t τ

def sourceSlopeMass (g : Fin c.K → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, runKernel c z g t τ * heldSlope c z τ

theorem runKernel_measurable (g : Fin c.K → ℝ → ℝ) (hg : ∀ k, Measurable (g k)) :
    Measurable (Function.uncurry (runKernel c z g)) := by
  unfold Function.uncurry runKernel feedbackKernel impulse
  apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) _ measurable_const
  exact (((heldSlope_measurable c z).comp measurable_fst).div_const _).mul
    (Finset.measurable_sum _ fun i _ => ((hg i).comp measurable_fst).mul (by fun_prop))

theorem runKernel_nonneg (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, 0 ≤ g k t) (t τ : ℝ) :
    0 ≤ runKernel c z g t τ := by
  unfold runKernel feedbackKernel
  split_ifs
  · exact mul_nonneg (div_nonneg (heldSlope_range c z hs hs' t).1 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hg k t) (by unfold impulse; positivity))
  · rfl

theorem runKernel_abs_le (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, g k t ∈ Icc 0 3) (t τ : ℝ) :
    |runKernel c z g t τ| ≤ 12 := by
  rw [abs_of_nonneg (runKernel_nonneg c z hs hs' g (fun k t => (hg k t).1) t τ)]
  unfold runKernel feedbackKernel
  split_ifs with h
  · have hi (k : Fin c.K) : impulse ((1/64:ℝ)^k.val) τ t ≤ 1 := by
      unfold impulse
      have hr : 0 ≤ (1/64:ℝ)^k.val := by positivity
      apply (mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sub_nonneg.mpr h.le)))).trans
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hg' : (∑ k, g k t * impulse ((1/64:ℝ)^k.val) τ t) ≤ 3*c.K := by
      calc
        _ ≤ ∑ _k : Fin c.K, (3:ℝ) := Finset.sum_le_sum fun k _ =>
          (mul_le_of_le_one_right (hg k t).1 (hi k)).trans (hg k t).2
        _ = _ := by simp [mul_comm]
    calc
      _ ≤ (heldSlope c z t / c.K) * (3*c.K) :=
        mul_le_mul_of_nonneg_left hg' (div_nonneg (heldSlope_range c z hs hs' t).1 (by positivity))
      _ = 3 * heldSlope c z t := by
        have hk : (c.K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.K_pos.ne'
        field_simp
      _ ≤ 12 := by linarith only [(heldSlope_range c z hs hs' t).2]
  · norm_num

/-- With the stated gate average the total mass on the source axis is at
most six. This is the factor multiplying the interpolation error in (4.9). -/
theorem sourceMass_le_six (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, 0 ≤ g k t)
    (hgavg : ∀ t ∈ Icc 0 c.S, (∑ k, g k t) ≤ (3/2:ℝ)*c.K)
    (t : ℝ) (ht : t ∈ Icc 0 c.S) : sourceMass c z g t ≤ 6 := by
  let a := heldSlope c z
  have ha := heldSlope_range c z hs hs' t
  have hb := kernel_source_time_bounds (a := a) (g := g) (fun k => (1/64:ℝ)^k.val)
    (fun _ => 0) (fun _ => le_rfl) ht.1 ha.1 (fun k => hg k t)
    (show IntervalIntegrable a volume 0 t by
      apply intervalIntegrable_iff.mpr
      exact IntegrableOn.of_bound measure_Ioc_lt_top (heldSlope_measurable c z).aestronglyMeasurable
        4 (Filter.Eventually.of_forall fun x => by
          simpa [a, Real.norm_eq_abs, abs_of_nonneg (heldSlope_range c z hs hs' x).1]
            using (heldSlope_range c z hs hs' x).2))
  unfold sourceMass runKernel
  rw [← intervalIntegral.integral_of_le ht.1]
  calc
    _ ≤ a t / c.K * (∑ k, g k t) := hb.1
    _ ≤ a t / c.K * (3/2*c.K) :=
      mul_le_mul_of_nonneg_left (hgavg t ht) (div_nonneg ha.1 (Nat.cast_nonneg _))
    _ = a t * (3/2) := by
      have hk : (c.K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.K_pos.ne'
      field_simp
    _ ≤ 6 := by dsimp only [a]; linarith only [ha.2]

/-- Averaging retains the same interpolation coefficient for the entire run. -/
theorem mean_sourceMass_le_six (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, 0 ≤ g k t)
    (hgavg : ∀ t ∈ Icc 0 c.S, (∑ k, g k t) ≤ (3/2:ℝ)*c.K) :
    timeMean c.S (sourceMass c z g) ≤ 6 := by
  unfold timeMean
  rw [intervalIntegral.integral_of_le c.S_pos.le]
  apply (div_le_iff₀ c.S_pos).mpr
  calc
    _ ≤ ∫ _ : ℝ in Ioc 0 c.S, (6:ℝ) := by
      apply integral_mono_of_nonneg _ (by simp :
        Integrable (fun _ : ℝ => (6:ℝ)) (volume.restrict (Ioc 0 c.S))) _
      · exact Filter.Eventually.of_forall fun t =>
          integral_nonneg fun τ => runKernel_nonneg c z hs hs' g hg t τ
      · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 c.S) measurableSet_Ioc] with t ht
        exact sourceMass_le_six c z hs hs' g hg hgavg t ⟨ht.1.le, ht.2⟩
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc]; simp [max_eq_left c.S_pos.le, mul_comm]

variable [Nonempty (Fin n)]

/-- The (4.9) payoff difference at one source and one column. The raised
anchor is eliminated using its lower bound one fifth. -/
def rawColumnScore (τ : ℝ) (j : Fin n) : ℝ :=
  physicalScore c z τ j - 1/5*(1+heldSlope c z τ) +
    (max (1/5) (payoffScale s * rowPay z.anchor (fun i => z.R i j)) - 1/5)/4

def rawVolterraIntegrand (g : Fin c.K → ℝ → ℝ) (pick : ℝ → Fin n) (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, runKernel c z g t τ * rawColumnScore c z τ (pick t)

/-- In terms of original game payoffs (4.9) removes the row anchor.
Column regret is evaluated at the physical source center. -/
theorem rawColumnScore_eq (τ : ℝ) (j : Fin n) :
    let v := physicalIndex c τ
    let θ := cellFraction c τ
    let a := heldSlope c z τ
    rawColumnScore c z τ j =
      payoffScale s * (rowPay (feedbackRow s (z.firstDual v)) (fun i => z.R i j) -
        3/(4*(c.K:ℝ))*∑ k : Fin c.K, rowPay (z.continuousBranch c k.val v θ) (fun i => z.R i j) +
        a * WeightedTest.gap z.C (physicalCenter c z τ) j) - 1/4 - a/5 := by
  dsimp only
  unfold rawColumnScore physicalScore continuousSeparationScore
  dsimp only
  change payoffScale s * (_ - rowPay (continuousCenter c z _ _) _ +
    heldSlope c z τ * WeightedTest.gap z.C (physicalCenter c z τ) j) - _ - _ + _ = _
  rw [continuousCenter, rowPay_anchor]
  ring

theorem rawColumnScore_bound (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (τ : ℝ) (hτ : τ ∈ Icc 0 c.S) (j : Fin n) : |rawColumnScore c z τ j| ≤ 25 := by
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp (physicalScore_abs_le c z hs hs' τ hτ j)
  obtain ⟨ha₁,ha₂⟩ := heldSlope_range c z hs hs' τ
  obtain ⟨hk₁,hk₂⟩ := payoffScale_bounds hs hs'
  have hy := rowPay_bounds _ _ z.anchorMix (fun i => z.Runit i j)
  let y := payoffScale s * rowPay z.anchor (fun i => z.R i j)
  have hy₁ : y ≤ 1 := (mul_le_of_le_one_right hk₁.le hy.2).trans hk₂
  have hl := le_max_left (1/5:ℝ) y
  have hu : max (1/5:ℝ) y ≤ 1 := max_le (by norm_num) hy₁
  change |physicalScore c z τ j - 1/5*(1+heldSlope c z τ) + (max (1/5) y - 1/5)/4| ≤ 25
  apply abs_le.mpr
  constructor <;> linarith only [hp₁,hp₂,ha₁,ha₂,hl,hu]

private theorem subtract_slope_measurable (F a : ℝ → ℝ) (b : ℝ)
    (hF : Measurable F) (ha : Measurable a) :
    Measurable (fun τ => F τ - 1/5*(1+a τ) + b) :=
  (hF.sub (measurable_const.mul (measurable_const.add ha))).add measurable_const

private theorem measurable_later_column {N : ℕ} (F : ℝ → Fin N → ℝ)
    (hF : ∀ j, Measurable (fun τ => F τ j)) (p : ℝ → Fin N) (hp : Measurable p) :
    Measurable (Function.uncurry (fun t τ => F τ (p t))) := by
  have hm : Measurable (fun v : ℝ × Fin N => F v.1 v.2) :=
    measurable_from_prod_countable_left hF
  have ht : Measurable (fun v : ℝ × ℝ => (v.2,p v.1)) :=
    measurable_snd.prodMk (hp.comp measurable_fst)
  exact hm.comp ht

theorem rawScore_uncurry_measurable (pick : ℝ → Fin n) (hpick : Measurable pick) :
    Measurable (Function.uncurry (fun t τ => rawColumnScore c z τ (pick t))) :=
  measurable_later_column (rawColumnScore c z) (fun j =>
    subtract_slope_measurable (fun τ => physicalScore c z τ j) (heldSlope c z)
      ((max (1/5) (payoffScale s*rowPay z.anchor (fun i => z.R i j))-1/5)/4)
      (physicalScore_measurable c z j) (heldSlope_measurable c z)) pick hpick

theorem raw_warm_end_le (c : Clock) :
    c.h*(window c.h (c.H-1):ℝ) ≤ c.S := by
  have hLT : ((window c.h (c.H-1):ℕ):ℝ) ≤ c.T := Nat.cast_le.mpr c.warm_within_horizon.le
  calc _ ≤ c.h*c.T := mul_le_mul_of_nonneg_left hLT c.h_pos.le
       _ = c.S := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr c.T_pos.ne')

theorem raw_pointwise (hm : 0 < m) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (j : Fin n) (τ : ℝ) (hτS : τ ∈ Icc 0 c.S) :
    0 ≤ rawColumnScore c z τ j + clipA s + clipB s*heldSlope c z τ +
      (if τ<c.h*(window c.h (c.H-1):ℝ) then payoffScale s*(1-s)*(3/20) else 0) + c.mu := by
  let U := c.h*(window c.h (c.H-1):ℝ)
  let d := payoffScale s*(1-s)*(3/20)
  have h := physical_separation c z hm hs hs' hv τ hτS j
  have hw := physicalIndex_warm_iff c hτS
  have hind : payoffScale s * clipPenalty s (decide (physicalIndex c τ < window c.h (c.H-1))) =
      (if τ<U then d else 0) := by
    by_cases hp : τ<U
    · rw [if_pos hp, decide_eq_true (hw.mpr hp)]
      dsimp [clipPenalty,d]
      ring
    · have hn : ¬physicalIndex c τ < window c.h (c.H-1) := fun hi => hp (hw.mp hi)
      rw [if_neg hp, decide_eq_false hn]
      simp [clipPenalty]
  change 1/5*(1+heldSlope c z τ) - (clipA s + clipB s*heldSlope c z τ) -
    payoffScale s*clipPenalty s (decide (physicalIndex c τ < window c.h (c.H-1))) - c.mu ≤
    physicalScore c z τ j at h
  rw [hind] at h
  change 0 ≤ physicalScore c z τ j - 1/5*(1+heldSlope c z τ) + _ +
    clipA s + clipB s*heldSlope c z τ + (if τ<U then d else 0) + c.mu
  linarith only [h, le_max_left (1/5:ℝ) (payoffScale s * rowPay z.anchor (fun i => z.R i j))]

set_option maxHeartbeats 500000 in
/-- The weighted raw separation inequality itself. The feedback, both source
masses and every term in the warm-up cost are computed from the same run.
It applies to every measurable future selector, including a best response. -/
theorem rawVolterra_separated (hm : 0 < m) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (hv : s < value) (g : Fin c.K → ℝ → ℝ) (hgM : ∀ k, Measurable (g k))
    (hg : ∀ k t, g k t ∈ Icc 0 3)
    (hgavg : ∀ t ∈ Icc 0 c.S, (∑ k, g k t) ≤ (3/2:ℝ)*c.K)
    (pick : ℝ → Fin n) (hpick : Measurable pick) :
    0 ≤ timeMean c.S (rawVolterraIntegrand c z g pick) +
      clipA s * timeMean c.S (sourceMass c z g) +
      clipB s * timeMean c.S (sourceSlopeMass c z g) +
      timeMean c.S (initialIntegrand c z g) + 6*c.mu := by
  let U : ℝ := c.h*(window c.h (c.H-1):ℝ)
  let d := payoffScale s*(1-s)*(3/20)
  let X := fun t τ => rawColumnScore c z τ (pick t)
  have hsep (t : ℝ) (ht : t ∈ Icc 0 c.S) (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
      0 ≤ X t τ + clipA s + clipB s*heldSlope c z τ + (if τ<U then d else 0) + c.mu :=
    raw_pointwise c z hm hs hs' hv (pick t) τ ⟨hτ.1,hτ.2.trans ht.2⟩
  have hint := raw_kernel_mean_separated (S := c.S) (U := U) (A := clipA s) (B := clipB s)
    (d := d) (μ := c.mu) (CW := 12) (CX := 25) (Ca := 4) (runKernel c z g) X (heldSlope c z) c.S_pos
    (mul_nonneg c.h_pos.le (Nat.cast_nonneg _)) (raw_warm_end_le c) (runKernel_measurable c z g hgM)
    (rawScore_uncurry_measurable c z pick hpick) (heldSlope_measurable c z) (fun t _ τ _ => runKernel_abs_le c z hs hs' g hg t τ)
    (fun t _ τ hτ => rawColumnScore_bound c z hs hs' τ hτ (pick t))
    (fun τ _ => by simpa only [abs_of_nonneg (heldSlope_range c z hs hs' τ).1]
                    using (heldSlope_range c z hs hs' τ).2)
    (fun t _ τ _ => runKernel_nonneg c z hs hs' g (fun k v => (hg k v).1) t τ)
    (fun t τ h => by simp [runKernel,feedbackKernel, not_lt_of_ge h]) hsep
  change 0 ≤ timeMean c.S (rawVolterraIntegrand c z g pick) +
      clipA s * timeMean c.S (sourceMass c z g) +
      clipB s * timeMean c.S (sourceSlopeMass c z g) +
      timeMean c.S (initialIntegrand c z g) + c.mu*timeMean c.S (sourceMass c z g) at hint
  exact hint.trans (add_le_add_right (by
    simpa only [mul_comm c.mu (6:ℝ)] using mul_le_mul_of_nonneg_left
      (mean_sourceMass_le_six c z hs hs' g (fun k t => (hg k t).1) hgavg) c.mu_pos.le) _)

end Feedback.MatrixRun
