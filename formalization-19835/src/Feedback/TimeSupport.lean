import Feedback.Support
import Feedback.FutureColumn
import Feedback.Realized

/-! The common half-plane for the source-time integral in Step 4 of the
Volterra reduction. The separator comes from the actual second LP saddle,
before quantifying over future observations and over branch coefficients. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback

namespace TimeSupport

def threshold (s : ℝ) : ℝ := s*(4/5)/(1-s)

def cell (c : Clock) (τ : ℝ) : Fin c.T :=
  ⟨min ⌊τ/c.h⌋₊ (c.T-1), by have := c.T_pos; omega⟩

theorem cell_measurable (c : Clock) : Measurable (cell c) := by
  let pick (i : ℕ) : Fin c.T := ⟨min i (c.T-1), by have := c.T_pos; omega⟩
  exact (measurable_from_nat (f := pick)).comp ((measurable_id.div_const c.h).nat_floor)

private theorem measurable_table {K n : ℕ} (table : Fin K → Fin n → ℝ)
    {idx : ℝ → Fin K} {pick : ℝ → Fin n} (hi : Measurable idx) (hj : Measurable pick) :
    Measurable (fun p : ℝ × ℝ => table (idx p.1) (pick p.2)) := by
  let f (p : Fin K × Fin n) := table p.1 p.2
  have hf : Measurable f := measurable_of_finite f
  exact hf.comp ((hi.comp measurable_fst).prodMk (hj.comp measurable_snd))

end TimeSupport

namespace MatrixRun
open WeightedTest TimeSupport

variable {m n : ℕ} {s v : ℝ} (c : Clock) (z : MatrixRun m n c.K c.T (c.D m) c.h s v)
variable [Nonempty (Fin m)] [Nonempty (Fin n)]

def sourceRow (τ : ℝ) := feedbackRow s (z.firstDual (cell c τ).val)

/-- A single Borel function of source time. The simplex argument is the
first dual row that was actually sent to the bank at that time. -/
theorem source_halfplanes_of_failed_second
    (hs : 0 < s) (hs' : s ≤ 1/5)
    (second : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      EndpointSaddle (1/5) z.R (base z.R q) (gap z.C q))
    (failed : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      threshold s < psi (1/5) (rowRegret z.R q (second i).y) (colRegret z.C q (second i).y)) :
    let η := fun τ => dualWeight (1/5) (second (cell c τ)).π
    Measurable η ∧ ∀ τ, η τ ∈ Icc (1/5) (4/5) ∧ ∀ j, Support.feasible (η τ) (threshold s)
      (base z.R (z.sourceRow c τ) j) (base z.C (z.sourceRow c τ) j) := by
  dsimp only
  refine ⟨(measurable_of_finite (fun i => dualWeight (1/5) (second i).π)).comp
    (cell_measurable c), ?_⟩
  intro τ
  let i := cell c τ
  let q := feedbackRow s (z.firstDual i.val)
  have hq : isRowMix q := feedbackRow_mix s (z.firstDual i.val) hs (by linarith)
  have hf := actual_dual_of_failed_output (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num) z.R z.C q (threshold s) (second i) (failed i)
  obtain ⟨j₀,hj₀⟩ := top_attained (base z.C q)
  have hcert := dual_halfplane (1/5) (threshold s) (second i).π q z.R z.C j₀
    (by norm_num) (by norm_num) hq z.Runit z.Cunit
    (fun j => by simpa only [gap, hj₀, base] using hf j)
  obtain ⟨hlo,hhi⟩ := dualWeight_bounds (1/5) (second i).π (by norm_num)
  refine ⟨⟨hlo, by linarith⟩, fun j => ?_⟩
  exact ⟨(rowPay_bounds _ _ hq (fun k => z.Runit k j)).1,
    (rowPay_bounds _ _ hq (fun k => z.Runit k j)).2,
    (rowPay_bounds _ _ hq (fun k => z.Cunit k j)).1,
    (rowPay_bounds _ _ hq (fun k => z.Cunit k j)).2, (hcert j).le⟩

end MatrixRun

namespace TimeSupport

theorem measurable_value {Ω : Type*} [MeasurableSpace Ω] {η U V : Ω → ℝ}
    (hη : Measurable η) (hU : Measurable U) (hV : Measurable V) (b : ℝ) :
    Measurable (fun x => Support.value (η x) b (U x) (V x)) := by
  unfold Support.value
  fun_prop

/-- At fixed source time the support has the same upper bound for every
future column, including a time-dependent choice, and either sign of V.
No measurability, continuity or derivative of the future choice beyond its
ordinary Borel measurability is needed. -/
theorem future_branch {n : ℕ} [Nonempty (Fin n)] {X Y : Fin n → ℝ}
    {η b κ U V α τ S : ℝ} {a : ℝ → ℝ}
    (hη : 0 < η) (hη' : η < 1) (hκ : 0 ≤ κ)
    (hp : ∀ j, Support.feasible η b (X j) (Y j))
    (pick : ℝ → Fin n) (hpick : Measurable pick) (hτ : τ ≤ S)
    (ha : IntervalIntegrable a volume τ S) (ha₀ : ∀ t, 0 ≤ a t) (hα : 0 ≤ α) :
    (∫ t in τ..S, (impulse α τ t * a t) * (U*(κ*X (pick t)) + V*(κ*Y (pick t)))) ≤
      (∫ t in τ..S, impulse α τ t * a t) * (κ * Support.value η b U V) := by
  let w (t : ℝ) := impulse α τ t * a t
  let score (j : Fin n) := U*(κ*X j) + V*(κ*Y j)
  have hi := ha.continuousOn_mul (show ContinuousOn (impulse α τ) (uIcc τ S) by
    unfold impulse; fun_prop)
  have hw : IntegrableOn w (Ioc τ S) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mp hi
  have hm := (measurable_of_finite score).comp hpick
  have hs : IntegrableOn (fun t => w t * score (pick t)) (Ioc τ S) :=
    hw.mul_bdd hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => WeightedTest.le_top (fun j => ‖score j‖) (pick t))
  rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
  apply Support.future_integral w pick X Y U V κ η b hη hη' hκ hp _ hw hs
  exact Filter.Eventually.of_forall fun t =>
    mul_nonneg (mul_nonneg hα (Real.exp_pos _).le) (ha₀ t)

theorem value_nonneg {η b : ℝ} (hη : 0 < η) (hη' : η < 1) (hb : b ≤ 1) (U V : ℝ) :
    0 ≤ Support.value η b U V := by
  have h : Support.feasible η b 0 0 := ⟨le_rfl, zero_le_one, le_rfl, zero_le_one, by linarith⟩
  simpa only [mul_zero, add_zero] using Support.bound (U:=U) (V:=V) hη hη' h

/-- Replacing the backward mass by the forward state costs at most six
times the unsigned tracking defect. -/
theorem replace_weight (A B W : ℝ) (hW : W ∈ Icc 0 6) :
    B * W ≤ A * W + 6 * |B-A| := by
  have h := mul_le_mul (le_abs_self (B-A)) hW.2 hW.1 (abs_nonneg _)
  linarith only [h]

/-- Keep the source separator in the expression until the discrete
coefficients have been replaced by their continuous-scale counterparts.
The panel approximation is applied to this function before taking gains. -/
theorem frozen_sum {ι : Type*} (panels : Finset ι) (U V A B raw : ι → ℝ) (η b κ : ℝ)
    (hsix : ∀ i ∈ panels, κ*Support.value η b (U i) (V i) ∈ Icc 0 6)
    (hraw : ∀ i ∈ panels, raw i ≤ B i * (κ*Support.value η b (U i) (V i))) :
    (∑ i ∈ panels, raw i) ≤
      (∑ i ∈ panels, A i * (κ * Support.value η b (U i) (V i))) +
      6 * ∑ i ∈ panels, |B i-A i| := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi =>
    (hraw i hi).trans (replace_weight (A i) (B i) _ (hsix i hi))

/-- The correct reference relaxation includes the *minimum of the two
summed gains*, after all future observations are integrated at a common
source and their backward branch masses are replaced. -/
theorem source_gain {ι : Type*} (panels : Finset ι) (U V A B raw : ι → ℝ)
    {η b κ : ℝ} (hη : 1/5 ≤ η) (hη' : η ≤ 4/5) (hbκ : 0 ≤ κ*b)
    (hcal : κ*(2-5*b/4)=7/4) (hA : ∀ i ∈ panels, 0 ≤ A i)
    (hsix : ∀ i ∈ panels, κ*Support.value η b (U i) (V i) ∈ Icc 0 6)
    (hraw : ∀ i ∈ panels, raw i ≤ B i * (κ*Support.value η b (U i) (V i))) :
    (∑ i ∈ panels, raw i) ≤
      (∑ i ∈ panels, A i*Support.reference (U i) (V i)) -
      ((∑ i ∈ panels, A i*((1-κ)*|max (U i) 0-max (V i) 0|)) +
        min (∑ i ∈ panels, A i*(κ*b*Support.gainLeft (U i) (V i)))
            (∑ i ∈ panels, A i*(κ*b*Support.gainRight (U i) (V i)))) +
      6 * ∑ i ∈ panels, |B i-A i| := by
  have h := Support.sum_saving panels U V A hA hη hη' hbκ hcal
  simp_rw [mul_sub, Finset.sum_sub_distrib] at h
  have hr := frozen_sum panels U V A B raw η b κ hsix hraw
  linarith only [h, hr]

theorem scaled_range {η s U V : ℝ} (hs : 0 < s) (hs' : s ≤ 1/5)
    (hη : η ∈ Icc (1/5) (4/5)) (hsix : Support.reference U V ≤ 6) :
    payoffScale s * Support.value η (threshold s) U V ∈ Icc 0 6 := by
  obtain ⟨hb,hκ,hκ',hcal⟩ := Support.paper_parameters hs hs'
  have hb' : threshold s ≤ 1 := (div_le_one (by linarith : 0 < 1-s)).mpr (by linarith)
  have hη₀ := hη.1
  have hη₁ := hη.2
  have hk : 0 ≤ payoffScale s * threshold s := mul_nonneg hκ.le hb
  refine ⟨mul_nonneg hκ.le (value_nonneg (by linarith) (by linarith) hb' U V), ?_⟩
  have main : 0 ≤ (1-payoffScale s)*|max U 0-max V 0| :=
    mul_nonneg (sub_nonneg.mpr hκ') (abs_nonneg _)
  have left (u v : ℝ) : 0 ≤ Support.gainLeft u v := by
    unfold Support.gainLeft
    exact le_min (by positivity) (by positivity)
  rcases le_total η (1/2) with h | h
  · have hsave := Support.saving_left hη₀ h hk hcal U V
    linarith only [hsix,main,hsave,mul_nonneg hk (left U V)]
  · have hsave := Support.saving_right h hη₁ hk hcal U V
    have hR : 0 ≤ Support.gainRight U V := left V U
    linarith only [hsix,main,hsave,mul_nonneg hk hR]

def gain {K : ℕ} (κ b : ℝ) (A U V : Fin K → ℝ) : ℝ :=
  (∑ i, A i*((1-κ)*|max (U i) 0-max (V i) 0|)) +
    min (∑ i, A i*(κ*b*Support.gainLeft (U i) (V i)))
        (∑ i, A i*(κ*b*Support.gainRight (U i) (V i)))

def columnIntegral {n : ℕ} (κ α τ S U V : ℝ) (a : ℝ → ℝ)
    (pick : ℝ → Fin n) (X Y : Fin n → ℝ) : ℝ :=
  ∫ t in τ..S, (impulse α τ t*a t)*(U*(κ*X (pick t)) + V*(κ*Y (pick t)))

/-- Integrability of a signed future-observation integral as the source
moves. A bound on the causal triangle suffices even if extending the
exponential kernel behind that triangle gives an unbounded function. -/
theorem future_intervalIntegrable {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D)
    (F : ℝ × ℝ → ℝ) (hm : Measurable F)
    (hb : ∀ τ ∈ Icc 0 S, ∀ t ∈ Ioc τ S, ‖F (τ,t)‖ ≤ D) :
    IntervalIntegrable (fun τ => ∫ t in τ..S, F (τ,t)) volume 0 S := by
  let G (p : ℝ × ℝ) := if 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ S then F p else 0
  have hmG : Measurable G := by
    apply Measurable.ite _ hm measurable_const
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  let ν := volume.restrict (Ioc (0:ℝ) S)
  have hi : Integrable G (ν.prod ν) := by
    apply Integrable.of_bound hmG.aestronglyMeasurable D
    apply Filter.Eventually.of_forall
    rintro ⟨τ,t⟩
    dsimp only [G]
    split_ifs with h
    · exact hb τ ⟨h.1,h.2.1.le.trans h.2.2⟩ t h.2
    · simpa only [norm_zero] using hD
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr
  apply hi.integral_prod_left.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 S) measurableSet_Ioc] with τ hτ
  change (∫ t in Ioc 0 S, G (τ,t)) = ∫ t in τ..S, F (τ,t)
  have he : ∀ t ∈ Ioc 0 S, G (τ,t) = (Ioi τ).indicator (fun t => F (τ,t)) t := by
    intro t ht
    simp only [G, hτ.1.le, true_and, ht.2, and_true, Set.indicator_apply, mem_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi, max_eq_right hτ.1.le, intervalIntegral.integral_of_le hτ.2]

/-- Integrated comparison in the same normalization as the analytic
estimates. The gain has already been taken separately at each source; no
interchange of a minimum with an integral is used. -/
theorem mean_comparison {S : ℝ} (hS : 0 < S) {raw relaxed gainAt defect : ℝ → ℝ}
    (hr : IntervalIntegrable raw volume 0 S) (hl : IntervalIntegrable relaxed volume 0 S)
    (hg : IntervalIntegrable gainAt volume 0 S) (hd : IntervalIntegrable defect volume 0 S)
    (h : ∀ τ ∈ Icc 0 S, raw τ ≤ relaxed τ - gainAt τ + 6*defect τ) :
    timeMean S raw ≤ timeMean S relaxed - timeMean S gainAt + 6*timeMean S defect := by
  have hh := intervalIntegral.integral_mono_on hS.le hr ((hl.sub hg).add (hd.const_mul 6)) h
  rw [intervalIntegral.integral_add (hl.sub hg) (hd.const_mul 6),
    intervalIntegral.integral_sub hl hg, intervalIntegral.integral_const_mul] at hh
  have := div_le_div_of_nonneg_right hh hS.le
  simpa only [timeMean,add_div,sub_div,mul_div_assoc] using this

theorem mean_scale_average {K : ℕ} {S : ℝ} (f : Fin K → ℝ → ℝ)
    (hf : ∀ i, IntervalIntegrable (f i) volume 0 S) :
    timeMean S (fun t => (∑ i, f i t)/K) = (∑ i, timeMean S (f i))/K := by
  unfold timeMean
  simp_rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun i _ => hf i)]
  rw [← Finset.sum_div]
  ring

end TimeSupport

namespace MatrixRun
open TimeSupport WeightedTest
variable {m n : ℕ} {s value : ℝ} (c : Clock) (z : MatrixRun m n c.K c.T (c.D m) c.h s value)
variable [Nonempty (Fin m)] [Nonempty (Fin n)]

set_option maxHeartbeats 1600000 in
omit [Nonempty (Fin m)] [Nonempty (Fin n)] in
/-- Measurability and integrability of the signed branch on the causal
triangle, for the two payoff matrices and the row fed back on each cell.
The uniform coefficient bounds are needed only on the finite horizon. -/
theorem columnIntegral_integrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {U V : ℝ → ℝ} (hU : Measurable U) (hV : Measurable V) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ τ ∈ Icc 0 c.S, |U τ| + |V τ| ≤ M)
    (pick : ℝ → Fin n) (hpick : Measurable pick) (α : ℝ) (hα : 0 ≤ α) :
    IntervalIntegrable (fun τ => columnIntegral (payoffScale s) α τ c.S (U τ) (V τ)
      (heldSlope c z) pick (base z.R (z.sourceRow c τ)) (base z.C (z.sourceRow c τ)))
      volume 0 c.S := by
  let q (i : Fin c.T) := feedbackRow s (z.firstDual i.val)
  let X (p : ℝ × ℝ) := base z.R (q (cell c p.1)) (pick p.2)
  let Y (p : ℝ × ℝ) := base z.C (q (cell c p.1)) (pick p.2)
  let κ := payoffScale s
  have hX : Measurable X := measurable_table (fun i => base z.R (q i)) (cell_measurable c) hpick
  have hY : Measurable Y := measurable_table (fun i => base z.C (q i)) (cell_measurable c) hpick
  let F (p : ℝ × ℝ) := (impulse α p.1 p.2 * heldSlope c z p.2) *
    (U p.1*(κ*X p) + V p.1*(κ*Y p))
  change IntervalIntegrable (fun τ => ∫ t in τ..c.S, F (τ,t)) volume 0 c.S
  have hm : Measurable F := by
    exact ((show Measurable (fun p : ℝ × ℝ => impulse α p.1 p.2) by unfold impulse; fun_prop).mul
      ((z.heldSlope_measurable c).comp measurable_snd)).mul (((hU.comp measurable_fst).mul
        (hX.const_mul κ)).add ((hV.comp measurable_fst).mul (hY.const_mul κ)))
  apply future_intervalIntegrable c.S_pos.le (show 0 ≤ α*4*M by positivity) F hm
  intro τ hτ t ht
  have hq : isRowMix (q (cell c τ)) :=
    feedbackRow_mix s _ (by linarith) (by linarith)
  have hX₁ : X (τ,t) ∈ Icc 0 1 := rowPay_bounds _ _ hq (fun k => z.Runit k (pick t))
  have hY₁ : Y (τ,t) ∈ Icc 0 1 := rowPay_bounds _ _ hq (fun k => z.Cunit k (pick t))
  have hκ := payoffScale_bounds hs hs'
  have unit (v x : ℝ) (hx : x ∈ Icc 0 1) : |v*(κ*x)| ≤ |v| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hκ.1.le hx.1)]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact (mul_le_of_le_one_right hκ.1.le hx.2).trans hκ.2
  have hscore := (abs_add_le _ _).trans (add_le_add
    (unit (U τ) _ hX₁) (unit (V τ) _ hY₁))
  have hker : impulse α τ t ∈ Icc 0 α := by
    refine ⟨mul_nonneg hα (Real.exp_pos _).le, mul_le_of_le_one_right hα ?_⟩
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
      (sub_nonneg.mpr ht.1.le))
  have ha := heldSlope_range c z hs hs' t
  change ‖(impulse α τ t*heldSlope c z t)*_‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hker.1 ha.1)]
  exact mul_le_mul (mul_le_mul hker.2 ha.2 ha.1 hα)
    (hscore.trans (hbd τ hτ)) (abs_nonneg _) (by positivity)

/-- The signed raw contribution is bounded with the same second-LP weight
for every scale. The source weight is retained explicitly so that the
discrete-to-continuum replacement can precede the head-panel saving. -/
theorem paper_frozen_support (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (second : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      EndpointSaddle (1/5) z.R (base z.R q) (gap z.C q))
    (failed : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      threshold s < psi (1/5) (rowRegret z.R q (second i).y) (colRegret z.C q (second i).y))
    (pick : ℝ → Fin n) (hpick : Measurable pick) (τ : ℝ) (hτ : τ ≤ c.S)
    (A U V : Fin c.K → ℝ) (hUV : ∀ i, Support.reference (U i) (V i) ≤ 6) :
    let a := heldSlope c z
    let α := fun i : Fin c.K => (1/64:ℝ)^i.val
    let η := dualWeight (1/5) (second (cell c τ)).π
    let b := threshold s
    let κ := payoffScale s
    let X := base z.R (z.sourceRow c τ)
    let Y := base z.C (z.sourceRow c τ)
    (∑ i, columnIntegral κ (α i) τ c.S (U i) (V i) a pick X Y) ≤
      (∑ i, A i * (κ * Support.value η b (U i) (V i))) +
      6 * ∑ i, |(∫ t in τ..c.S, impulse (α i) τ t * a t) - A i| := by
  intro a α η b κ X Y
  have hs₀ : 0 < s := by linarith
  have hf := (z.source_halfplanes_of_failed_second c hs₀ hs' second failed).2 τ
  have hη : η ∈ Icc (1/5) (4/5) := hf.1
  have hlo := hη.1
  have hhi := hη.2
  have ha := heldSlope_range c z hs hs'
  have hi : IntervalIntegrable a volume τ c.S := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).mpr
    exact IntegrableOn.of_bound measure_Ioc_lt_top (z.heldSlope_measurable c).aestronglyMeasurable
      4 (Filter.Eventually.of_forall fun t => by
        change ‖heldSlope c z t‖ ≤ 4
        simpa only [Real.norm_eq_abs, abs_of_nonneg (ha t).1] using (ha t).2)
  apply frozen_sum Finset.univ U V A (fun i => ∫ t in τ..c.S, impulse (α i) τ t * a t) _
    η b κ (fun i _ => scaled_range hs₀ hs' hη (hUV i))
  intro i _
  exact future_branch (η:=η) (by linarith) (by linarith) (payoffScale_bounds hs hs').1.le
    hf.2 pick hpick hτ hi (fun t => (ha t).1) (by dsimp [α]; positivity)

/-- The joint Step 4 comparison on an actual source cell, for every
measurable selector of future columns. The coefficients and the forward
filter weights may depend on the source. A pointwise upper bound of six
on the reference polygon is sufficient for the replacement cost. -/
theorem paper_source_support (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (second : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      EndpointSaddle (1/5) z.R (base z.R q) (gap z.C q))
    (failed : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      threshold s < psi (1/5) (rowRegret z.R q (second i).y) (colRegret z.C q (second i).y))
    (pick : ℝ → Fin n) (hpick : Measurable pick) (τ : ℝ) (hτ : τ ≤ c.S)
    (A U V : Fin c.K → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hUV : ∀ i, Support.reference (U i) (V i) ≤ 6) :
    let a := heldSlope c z
    let α := fun i : Fin c.K => (1/64:ℝ)^i.val
    let b := threshold s
    let κ := payoffScale s
    let X := base z.R (z.sourceRow c τ)
    let Y := base z.C (z.sourceRow c τ)
    (∑ i, columnIntegral κ (α i) τ c.S (U i) (V i) a pick X Y) ≤
      (∑ i, A i * Support.reference (U i) (V i)) - gain κ b A U V +
      6 * ∑ i, |(∫ t in τ..c.S, impulse (α i) τ t * a t) - A i| := by
  dsimp only
  have hs₀ : 0 < s := by linarith
  obtain ⟨_, hall⟩ := z.source_halfplanes_of_failed_second c hs₀ hs' second failed
  let η := dualWeight (1/5) (second (cell c τ)).π
  have hη : η ∈ Icc (1/5) (4/5) := (hall τ).1
  have hlo := hη.1
  have hhi := hη.2
  obtain ⟨hb,hκ,_,hcal⟩ := Support.paper_parameters hs₀ hs'
  have hr := z.paper_frozen_support c hs hs' second failed pick hpick τ hτ A U V hUV
  have hg := Support.sum_saving Finset.univ U V A (fun i _ => hA i) hlo hhi
    (κ:=payoffScale s) (b:=threshold s) (mul_nonneg hκ.le hb) hcal
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hg
  dsimp only at hr
  unfold gain
  dsimp only [η] at hg
  linarith only [hg, hr]

set_option maxHeartbeats 1200000 in
/-- Step 4 in physical time, including both integrability of the raw payoff
and the precise branch-mean normalization used in the bidirectional tracking
bound. The hypothesis of continuity concerns the filter coefficients, never
the source weight or the selected best column. -/
theorem paper_time_support (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (second : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      EndpointSaddle (1/5) z.R (base z.R q) (gap z.C q))
    (failed : ∀ i : Fin c.T, let q := feedbackRow s (z.firstDual i.val)
      threshold s < psi (1/5) (rowRegret z.R q (second i).y) (colRegret z.C q (second i).y))
    (pick : ℝ → Fin n) (hpick : Measurable pick) (A U V : Fin c.K → ℝ → ℝ)
    (hAc : ∀ i, Continuous (A i)) (hUc : ∀ i, Continuous (U i)) (hVc : ∀ i, Continuous (V i))
    (hA : ∀ τ ∈ Icc 0 c.S, ∀ i, 0 ≤ A i τ)
    (hUV : ∀ τ ∈ Icc 0 c.S, ∀ i, Support.reference (U i τ) (V i τ) ≤ 6) :
    let a := heldSlope c z
    let α := fun i : Fin c.K => (1/64:ℝ)^i.val
    let κ := payoffScale s
    let b := threshold s
    let raw := fun i τ => columnIntegral κ (α i) τ c.S (U i τ) (V i τ) a pick
      (base z.R (z.sourceRow c τ)) (base z.C (z.sourceRow c τ))
    let relaxed := fun τ => ∑ i, A i τ * Support.reference (U i τ) (V i τ)
    let gainAt := fun τ => gain κ b (fun i => A i τ) (fun i => U i τ) (fun i => V i τ)
    let defect := fun i τ => |(∫ t in τ..c.S, impulse (α i) τ t * a t) - A i τ|
    timeMean c.S (fun τ => (∑ i, raw i τ)/c.K) ≤
      timeMean c.S (fun τ => relaxed τ/c.K) - timeMean c.S (fun τ => gainAt τ/c.K) +
      6*((∑ i, timeMean c.S (defect i))/c.K) := by
  intro a α κ b raw relaxed gainAt defect
  have hα (i : Fin c.K) : 0 ≤ α i := by dsimp [α]; positivity
  have ha := heldSlope_range c z hs hs'
  have hraw (i : Fin c.K) : IntervalIntegrable (raw i) volume 0 c.S := by
    have h := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr c.S_pos.le)
      (((hUc i).abs.add (hVc i).abs).continuousOn)
    obtain ⟨x,_,hx⟩ := h
    exact z.columnIntegral_integrable c hs hs' (hUc i).measurable (hVc i).measurable
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun τ ht => hx ht) pick hpick _ (hα i)
  have hd (i : Fin c.K) : IntervalIntegrable (defect i) volume 0 c.S := by
    apply IntervalIntegrable.abs
    apply IntervalIntegrable.sub _ ((hAc i).intervalIntegrable 0 c.S)
    have hm : Measurable (fun p : ℝ × ℝ => impulse (α i) p.1 p.2*a p.2) := by
      exact (show Measurable (fun p : ℝ × ℝ => impulse (α i) p.1 p.2) by
        unfold impulse; fun_prop).mul ((heldSlope_measurable c z).comp measurable_snd)
    apply future_intervalIntegrable c.S_pos.le (mul_nonneg (hα i) (by norm_num : (0:ℝ) ≤ 4))
      _ hm
    intro τ _ t ht
    have h₀ : 0 ≤ impulse (α i) τ t := mul_nonneg (hα i) (Real.exp_pos _).le
    have h₁ : impulse (α i) τ t ≤ α i := mul_le_of_le_one_right (hα i)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα i))
        (sub_nonneg.mpr ht.1.le)))
    exact (abs_of_nonneg (mul_nonneg h₀ (ha t).1)).le.trans
      (mul_le_mul h₁ (ha t).2 (ha t).1 (hα i))
  have hl : Continuous relaxed := by unfold relaxed Support.reference; fun_prop
  have hg : Continuous gainAt := by
    unfold gainAt gain Support.gainRight Support.gainLeft
    fun_prop
  rw [← mean_scale_average defect hd]
  apply mean_comparison c.S_pos
  · apply IntervalIntegrable.div_const
    simpa only [← Finset.sum_apply] using
      IntervalIntegrable.sum (Finset.univ : Finset (Fin c.K)) (fun i _ => hraw i)
  · exact (hl.div_const _).intervalIntegrable _ _
  · exact (hg.div_const _).intervalIntegrable _ _
  · apply IntervalIntegrable.div_const
    simpa only [← Finset.sum_apply] using
      IntervalIntegrable.sum (Finset.univ : Finset (Fin c.K)) (fun i _ => hd i)
  · intro τ hτ
    have h := z.paper_source_support c hs hs' second failed pick hpick τ hτ.2
      (fun i => A i τ) (fun i => U i τ) (fun i => V i τ) (hA τ hτ) (hUV τ hτ)
    change (∑ i, raw i τ) ≤ relaxed τ - gainAt τ + 6*∑ i, defect i τ at h
    calc
      _ ≤ (relaxed τ - gainAt τ + 6*∑ i, defect i τ)/c.K :=
        div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
      _ = _ := by ring

end MatrixRun
end Feedback
