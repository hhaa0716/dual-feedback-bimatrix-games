import Feedback.RawFubini
import Feedback.RawVolterra
import Feedback.RawConvolutionBridge
import Feedback.DecouplingRow
import Feedback.DecouplingColumn
import Feedback.DecouplingColumnSum

/-! The two nested bank integrals at one observation. The gate is held at
the observation, the intermediate slope remains at its original time, and
the payoff comes from the earliest source. -/
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.Decoupling

theorem bank_continuous {K : ℕ} (w : Fin K → ℝ) : Continuous (densityBank w) :=
  (continuous_finsetSum _ (fun i _ => (continuous_density ((1/64:ℝ)^i.val)).const_mul (w i))).div_const _

private theorem bank_abs_bound {K : ℕ} (hK : 0 < K) (w : Fin K → ℝ) {M : ℝ}
    (hw : ∀ i, |w i| ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    |densityBank w u| ≤ M := by
  have hd (i : Fin K) : |scaleDensity i.val u| ≤ 1 := by
    let α := (1/64:ℝ)^i.val
    have hα : 0 ≤ α := by dsimp [α]; positivity
    change |density α u| ≤ 1
    rw [abs_of_nonneg (density_nonneg hα u)]
    exact (mul_le_of_le_one_right hα (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hu))).trans
        (pow_le_one₀ (by norm_num) (by norm_num))
  rw [densityBank, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hK)).mpr
  calc
    _ ≤ ∑ i, |w i * scaleDensity i.val u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, M := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hd i)).trans (hw i)
    _ = _ := by simp [mul_comm]

private theorem nested_bank_swap {K : ℕ} (hK : 0 < K) (w : Fin K → ℝ)
    (hw : ∀ i, |w i| ≤ 3) (t : ℝ) (b q : ℝ → ℝ) (hb : Measurable b) (hq : Measurable q)
    (hB : ∀ v ∈ Ioc 0 t, |b v| ≤ 4) (hQ : ∀ v ∈ Ioc 0 t, |q v| ≤ 1) :
    (∫ τ in Ioc 0 t, densityBank w (t-τ) * b τ *
       ∫ v in Ioc 0 τ, densityBank (fun _ : Fin K => 1) (τ-v)*q v) =
    ∫ v in Ioc 0 t, q v * ∫ τ in Ioc v t,
      densityBank w (t-τ)*b τ*densityBank (fun _ : Fin K => 1) (τ-v) := by
  let U := fun _ : Fin K => (1:ℝ)
  let F (τ v : ℝ) := (densityBank w (t-τ)*b τ)*(densityBank U (τ-v)*q v)
  have hm : Measurable (Function.uncurry F) :=
    (((bank_continuous w).measurable.comp (measurable_const.sub measurable_fst)).mul
      (hb.comp measurable_fst)).mul (((bank_continuous U).measurable.comp
        (measurable_fst.sub measurable_snd)).mul (hq.comp measurable_snd))
  have hbd (τ : ℝ) (hτ : τ ∈ Ioc 0 t) (v : ℝ) (hv : v ∈ Ioc 0 τ) : |F τ v| ≤ 12 := by
    dsimp only [F]
    simp only [abs_mul]
    have h1 := mul_le_mul (bank_abs_bound hK w hw (sub_nonneg.mpr hτ.2))
      (hB τ hτ) (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul (bank_abs_bound hK U (M := 1) (fun _ => by simp [U]) (sub_nonneg.mpr hv.2))
      (hQ v ⟨hv.1, hv.2.trans hτ.2⟩) (abs_nonneg _) (by norm_num)
    calc
      _ ≤ (3*4 : ℝ)*(1*1) := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = _ := by norm_num
  calc
    _ = ∫ τ in Ioc 0 t, ∫ v in Ioc 0 τ, F τ v := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro τ _
      dsimp only [F,U]
      rw [integral_const_mul]
    _ = _ := (causal_triangle_swap (by norm_num) F hm hbd).trans (by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v _
      dsimp only
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ _ => by dsimp only [F,U]; ring)

/-- The row kernel is the convolution of the two finite density mixtures
in the lag variable. This is the same convolution as in rowKernel_eq. -/
theorem nested_bank_row {K : ℕ} (hK : 0 < K) (w : Fin K → ℝ) (hw : ∀ i, |w i| ≤ 3)
    (t : ℝ) (q : ℝ → ℝ) (hq : Measurable q) (hQ : ∀ v ∈ Ioc 0 t, |q v| ≤ 1) :
    (∫ τ in Ioc 0 t, densityBank w (t-τ) *
       ∫ v in Ioc 0 τ, densityBank (fun _ : Fin K => 1) (τ-v)*q v) =
    ∫ v in Ioc 0 t, q v * ∫ r in (0:ℝ)..(t-v),
      densityBank w (t-v-r) * densityBank (fun _ : Fin K => 1) r := by
  have h := nested_bank_swap hK w hw t (fun _ => 1) q measurable_const hq
    (fun _ _ => by norm_num) hQ
  simp only [mul_one] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  dsimp only
  congr 1
  rw [← intervalIntegral.integral_of_le hv.2]
  have shift := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := t-v)
    (fun τ => densityBank w (t-τ)*densityBank (fun _ : Fin K => 1) (τ-v)) v
  simp only [zero_add,sub_add_cancel,add_sub_cancel_right] at shift
  simpa only [show ∀ r : ℝ, t-(r+v)=t-v-r by intro; ring] using shift.symm

/-- A time-varying intermediate slope stays inside every ordered pair of
branch kernels. These are precisely the cross terms of ColumnDecoupling.raw. -/
theorem bank_cross {K : ℕ} (w : Fin K → ℝ) (b : ℝ → ℝ) (hb : Measurable b)
    (hB : ∀ τ, |b τ| ≤ 4) {v t : ℝ} (hvt : v ≤ t) :
    (∫ τ in Ioc v t, densityBank w (t-τ)*b τ*densityBank (fun _ : Fin K => 1) (τ-v)) =
      (∑ i, ∑ j : Fin K, w i*DecouplingColumn.cross ((1/64:ℝ)^i.val) ((1/64:ℝ)^j.val) b t v)
        / (K:ℝ)^2 := by
  let H (i j : Fin K) (τ : ℝ) :=
    w i*((impulse ((1/64:ℝ)^i.val) τ t * b τ) * impulse ((1/64:ℝ)^j.val) v τ)
  have hbI : IntervalIntegrable b volume v t := by
    apply intervalIntegrable_iff.mpr
    exact IntegrableOn.of_bound measure_Ioc_lt_top hb.aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun τ => hB τ)
  have hI (i j : Fin K) : IntervalIntegrable (H i j) volume v t := by
    have h₁ : Continuous (fun τ => impulse ((1/64:ℝ)^i.val) τ t) := by unfold impulse; fun_prop
    have h₂ : Continuous (impulse ((1/64:ℝ)^j.val) v) := by unfold impulse; fun_prop
    exact ((hbI.continuousOn_mul h₁.continuousOn).mul_continuousOn h₂.continuousOn).const_mul _
  have point (τ : ℝ) :
      densityBank w (t-τ)*b τ*densityBank (fun _ : Fin K => 1) (τ-v) =
      (∑ i, ∑ j, H i j τ)/(K:ℝ)^2 := by
    let d₁ := fun i : Fin K => impulse ((1/64:ℝ)^i.val) τ t
    let d₂ := fun j : Fin K => impulse ((1/64:ℝ)^j.val) v τ
    have hp : (∑ i, w i*d₁ i)*b τ*(∑ j, d₂ j) = ∑ i, ∑ j, H i j τ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [H,d₁,d₂]
      ring
    simp only [densityBank,one_mul]
    change ((∑ i, w i*d₁ i)/(K:ℝ))*b τ*((∑ j, d₂ j)/(K:ℝ)) = _
    rw [← hp]
    ring
  rw [← intervalIntegral.integral_of_le hvt]
  simp_rw [point]
  have hsI (i : Fin K) : IntervalIntegrable (fun τ => ∑ j, H i j τ) volume v t := by
    have hsum := IntervalIntegrable.sum Finset.univ (fun j _ => hI i j)
    have heq : (fun τ => ∑ j, H i j τ) = ∑ j, H i j := by
      funext τ
      rw [Finset.sum_apply]
    rw [heq]
    exact hsum
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun i _ => hsI i)]
  apply congrArg (fun x : ℝ => x/(K:ℝ)^2)
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hI i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact intervalIntegral.integral_const_mul _ _

theorem nested_bank_column {K : ℕ} (hK : 0 < K) (w : Fin K → ℝ) (hw : ∀ i, |w i| ≤ 3)
    (t : ℝ) (b q : ℝ → ℝ) (hb : Measurable b) (hq : Measurable q)
    (hB : ∀ τ, |b τ| ≤ 4) (hQ : ∀ v ∈ Ioc 0 t, |q v| ≤ 1) :
    (∫ τ in Ioc 0 t, densityBank w (t-τ) * b τ *
       ∫ v in Ioc 0 τ, densityBank (fun _ : Fin K => 1) (τ-v)*q v) =
    ∫ v in Ioc 0 t, q v * ((∑ i, ∑ j : Fin K, w i *
        DecouplingColumn.cross ((1/64:ℝ)^i.val) ((1/64:ℝ)^j.val) b t v)/(K:ℝ)^2) := by
  rw [nested_bank_swap hK w hw t b q hb hq (fun τ _ => hB τ) hQ]
  exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by rw [bank_cross w b hb hB hv.2]

end Feedback.Decoupling

namespace Feedback.DecouplingColumn

/-- Although the held slope can jump, the two-branch integral is continuous
in the source time. Its dependence there factors through an exponential and
an indefinite integral of a locally integrable function. -/
theorem cross_continuous_source (α β t : ℝ) (b : ℝ → ℝ) (hb : Measurable b)
    (hB : ∀ u, |b u| ≤ 4) : Continuous (cross α β b t) := by
  let F (τ : ℝ) := (impulse α τ t * b τ)*impulse β 0 τ
  have hi (p r : ℝ) : IntervalIntegrable F volume p r := by
    have hiB : IntervalIntegrable b volume p r := by
      apply intervalIntegrable_iff.mpr
      exact IntegrableOn.of_bound measure_Ioc_lt_top hb.aestronglyMeasurable 4
        (Filter.Eventually.of_forall hB)
    exact (hiB.continuousOn_mul (by unfold impulse; fun_prop)).mul_continuousOn
      (by unfold impulse; fun_prop)
  have hc : Continuous (fun v => ∫ τ in v..t, F τ) := by
    simpa only [Pi.neg_def,intervalIntegral.integral_symm t] using (intervalIntegral.continuous_primitive hi t).neg
  have eqn (v : ℝ) : cross α β b t v = Real.exp (β*v)*(∫ τ in v..t, F τ) := by
    rw [cross, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro τ _
    dsimp only [F,impulse]
    rw [show -β*(τ-v)=β*v+(-β*(τ-0)) by ring, Real.exp_add]
    ring
  simp_rw [show cross α β b t = fun v => Real.exp (β*v)*(∫ τ in v..t, F τ) from funext eqn]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc

end Feedback.DecouplingColumn

namespace Feedback.MatrixRun

variable {m n : ℕ} {s value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem causalPayoff_eq_bank (hs : 0 < s) (hs' : s ≤ 1/2)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    causalPayoff c z a t = (3/4) * ∫ v in Ioc 0 t,
      Decoupling.densityBank (fun _ : Fin c.K => 1) (t-v)*heldRowSignal c z a v := by
  let q := heldRowSignal c z a
  let D (k : Fin c.K) (v : ℝ) := impulse ((1/64:ℝ)^k.val) v t * q v
  have hiq : IntervalIntegrable q volume 0 t := by
    apply intervalIntegrable_iff.mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top (heldRowSignal_measurable c z a).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (heldRowSignal_mem c z hs hs' a ha v).1]
      exact (heldRowSignal_mem c z hs hs' a ha v).2
  have hi (k : Fin c.K) : IntervalIntegrable (D k) volume 0 t :=
    hiq.continuousOn_mul (by unfold impulse; fun_prop)
  have eqn (v : ℝ) : Decoupling.densityBank (fun _ : Fin c.K => 1) (t-v)*q v =
      (∑ k, D k v)/(c.K:ℝ) := by
    simp only [Decoupling.densityBank, one_mul, D, Decoupling.scaleDensity, Decoupling.density,
      impulse, ← Finset.sum_mul]; ring
  change 3/(4*(c.K:ℝ))*(∑ k, ∫ v in Ioc 0 t, D k v) =
    (3/4) * ∫ v in Ioc 0 t, Decoupling.densityBank _ (t-v)*q v
  simp_rw [eqn, ← intervalIntegral.integral_of_le ht]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun k _ => hi k)]
  ring

theorem runKernel_test_eq_bank (g : Fin c.K → ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (Q : ℝ → ℝ) :
    (∫ τ in Ioc 0 t, runKernel c z g t τ*Q τ) =
      ∫ τ in Ioc 0 t, heldSlope c z t * Decoupling.densityBank (fun i => g i t) (t-τ)*Q τ := by
  simp only [← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro τ hτ
  simp only [runKernel,feedbackKernel,if_pos hτ.2, Decoupling.densityBank,
    Decoupling.scaleDensity, Decoupling.density,impulse]
  ring

private theorem physical_nesting (hs : 0 < s) (hs' : s ≤ 1/2)
    (g : Fin c.K → ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (b : ℝ → ℝ)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∫ τ in Ioc 0 t, runKernel c z g t τ*(b τ*causalPayoff c z a τ)) =
    ((3/4)*heldSlope c z t) * ∫ τ in Ioc 0 t,
      Decoupling.densityBank (fun i => g i t) (t-τ) * b τ *
      ∫ v in Ioc 0 τ, Decoupling.densityBank (fun _ : Fin c.K => 1) (τ-v) * heldRowSignal c z a v := by
  rw [runKernel_test_eq_bank c z g t ht, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
    rw [causalPayoff_eq_bank c z hs hs' a ha τ hτ.1.le]
    ring

/-- The exact cause of the row convolution term, with the anchored factor
and realized outer slope already applied. -/
theorem physical_nested_row (hs : 0 < s) (hs' : s ≤ 1/2)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, |g k t| ≤ 3) (t : ℝ) (ht : 0 ≤ t)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∫ τ in Ioc 0 t, runKernel c z g t τ*causalPayoff c z a τ) =
    ((3/4)*heldSlope c z t) * ∫ v in Ioc 0 t, heldRowSignal c z a v * ∫ r in (0:ℝ)..(t-v),
      Decoupling.densityBank (fun i => g i t) (t-v-r) * Decoupling.densityBank (fun _ : Fin c.K => 1) r := by
  have h := physical_nesting c z hs hs' g t ht (fun _ => 1) a ha
  simp only [one_mul,mul_one] at h
  rw [h, Decoupling.nested_bank_row c.K_pos _ (fun i => hg i t) t _ (heldRowSignal_measurable c z a)]
  intro v _
  exact (abs_of_nonneg (heldRowSignal_mem c z hs hs' a ha v).1).trans_le
    (heldRowSignal_mem c z hs hs' a ha v).2

/-- The exact negative term in the raw column kernel. The forward filter
and backward filter used to estimate its cross terms may be introduced
after this identity. -/
theorem physical_nested_column (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, |g k t| ≤ 3) (t : ℝ) (ht : 0 ≤ t)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∫ τ in Ioc 0 t, runKernel c z g t τ*(heldSlope c z τ*causalPayoff c z a τ)) =
    ((3/4)*heldSlope c z t) * ∫ v in Ioc 0 t, heldRowSignal c z a v *
      ((∑ i, ∑ j : Fin c.K, g i t *
        DecouplingColumn.cross ((1/64:ℝ)^i.val) ((1/64:ℝ)^j.val) (heldSlope c z) t v)/(c.K:ℝ)^2) := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : s ≤ 1/2 := by linarith
  rw [physical_nesting c z hs₀ hs₁ g t ht _ a ha,
    Decoupling.nested_bank_column c.K_pos _ (fun i => hg i t) t _ _
      (heldSlope_measurable c z) (heldRowSignal_measurable c z a)]
  · exact fun v => (abs_of_nonneg (heldSlope_range c z hs hs' v).1).trans_le (heldSlope_range c z hs hs' v).2
  · exact fun v _ => (abs_of_nonneg (heldRowSignal_mem c z hs₀ hs₁ a ha v).1).trans_le
      (heldRowSignal_mem c z hs₀ hs₁ a ha v).2

/-- The full signed row contribution against the paper's raw convolution
kernel. The tested column is fixed at this observation. -/
theorem physical_row_raw (hs : 0 < s) (hs' : s ≤ 1/2)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, |g k t| ≤ 3) (t : ℝ) (ht : 0 ≤ t)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∫ τ in Ioc 0 t, runKernel c z g t τ * heldRowSignal c z a τ) -
      (∫ τ in Ioc 0 t, runKernel c z g t τ * causalPayoff c z a τ) =
    ∫ v in Ioc 0 t, heldRowSignal c z a v * (heldSlope c z t *
      (Decoupling.densityBank (fun i => g i t) (t-v) -
        (3/4)*(∫ r in (0:ℝ)..(t-v), Decoupling.densityBank (fun i => g i t) (t-v-r) *
          Decoupling.densityBank (fun _ : Fin c.K => 1) r))) := by
  let w := fun i => g i t
  let U (v : ℝ) := Decoupling.densityBank w (t-v)
  let H (v : ℝ) := Decoupling.densityBank (Decoupling.rowCoeff w) (t-v) +
        (3/4)*Decoupling.weightedRowResidual w (t-v)
  let V (v : ℝ) := ∫ r in (0:ℝ)..(t-v), Decoupling.densityBank w (t-v-r) *
      Decoupling.densityBank (fun _ : Fin c.K => 1) r
  let q := heldRowSignal c z a
  let aₜ := heldSlope c z t
  have hid (v : ℝ) : U v - (3/4)*V v = H v := Decoupling.rowKernel_eq c.K_pos w (t-v)
  have hu : Continuous U := (Decoupling.bank_continuous w).comp (continuous_const.sub continuous_id)
  have hh : Continuous H :=
    (((Decoupling.bank_continuous (Decoupling.rowCoeff w)).comp (continuous_const.sub continuous_id))).add
      (((Decoupling.weightedRowResidual_continuous w).comp (continuous_const.sub continuous_id)).const_mul _)
  have hv : Continuous V := by
    have he : V = fun v => (4/3)*(U v-H v) := funext fun v => by linarith only [hid v]
    rw [he]
    exact (hu.sub hh).const_mul _
  have hqi : IntervalIntegrable q volume 0 t := by
    apply intervalIntegrable_iff.mpr
    exact IntegrableOn.of_bound measure_Ioc_lt_top (heldRowSignal_measurable c z a).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun v => (abs_of_nonneg (heldRowSignal_mem c z hs hs' a ha v).1).trans_le
        (heldRowSignal_mem c z hs hs' a ha v).2)
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hqi.continuousOn_mul ((hu.const_mul aₜ).continuousOn))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hqi.mul_continuousOn hv.continuousOn)
  rw [physical_nested_row c z hs hs' g hg t ht a ha, runKernel_test_eq_bank c z g t ht]
  change (∫ v in Ioc 0 t, aₜ*U v*q v) - ((3/4)*aₜ)*(∫ v in Ioc 0 t, q v*V v) = _
  rw [← integral_const_mul, ← integral_sub h₁ (h₂.const_mul ((3/4)*aₜ))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v _
  change aₜ*U v*q v-((3/4)*aₜ)*(q v*V v) = q v*(aₜ*(U v-(3/4)*V v))
  ring

/-- Both signed column terms combine into the raw kernel on the same source
payoff. The array A can in particular be the actual forward filters at t. -/
theorem physical_column_raw (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (g : Fin c.K → ℝ → ℝ) (hg : ∀ k t, |g k t| ≤ 3) (t : ℝ) (ht : 0 ≤ t)
    (A : Fin c.K → ℝ) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    heldSlope c z t*((∑ i, g i t * A i)/(c.K:ℝ))*causalPayoff c z a t -
      (∫ τ in Ioc 0 t, runKernel c z g t τ*(heldSlope c z τ*causalPayoff c z a τ)) =
    ∫ v in Ioc 0 t, heldRowSignal c z a v * ColumnDecoupling.raw (heldSlope c z t)
      (fun i => g i t) A (fun j => impulse ((1/64:ℝ)^j.val) v t)
      (fun i j => DecouplingColumn.cross ((1/64:ℝ)^i.val) ((1/64:ℝ)^j.val) (heldSlope c z) t v) := by
  let q := heldRowSignal c z a
  let aₜ := heldSlope c z t
  let L := (∑ i, g i t*A i)/(c.K:ℝ)
  let U := fun v => Decoupling.densityBank (fun _ : Fin c.K => 1) (t-v)
  let I (i j : Fin c.K) := DecouplingColumn.cross ((1/64:ℝ)^i.val) ((1/64:ℝ)^j.val) (heldSlope c z) t
  let V (v : ℝ) := (∑ i, ∑ j, g i t * I i j v)/(c.K:ℝ)^2
  have hQ : IntegrableOn q (Ioc 0 t) := by
    apply IntegrableOn.of_bound measure_Ioc_lt_top (heldRowSignal_measurable c z a).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun v => (abs_of_nonneg (heldRowSignal_mem c z (by linarith)
      (by linarith) a ha v).1).trans_le (heldRowSignal_mem c z (by linarith) (by linarith) a ha v).2
  have hU : Continuous U := (Decoupling.bank_continuous _).comp (continuous_const.sub continuous_id)
  have hI (i j : Fin c.K) : Continuous (I i j) := DecouplingColumn.cross_continuous_source _ _ _ _
    (heldSlope_measurable c z) (fun v => (abs_of_nonneg (heldSlope_range c z hs hs' v).1).trans_le
      (heldSlope_range c z hs hs' v).2)
  have hV : Continuous V :=
    (continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (hI i j).const_mul (g i t)))).div_const _
  have hiq := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hQ
  have hUQ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hiq.continuousOn_mul hU.continuousOn)
  have hQV := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hiq.mul_continuousOn hV.continuousOn)
  rw [physical_nested_column c z hs hs' g hg t ht a ha,
    causalPayoff_eq_bank c z (by linarith) (by linarith) a ha t ht]
  change aₜ*L*((3/4)*(∫ v in Ioc 0 t, U v*q v)) - ((3/4)*aₜ)*(∫ v in Ioc 0 t, q v*V v) = _
  rw [show aₜ*L*((3/4)*(∫ v in Ioc 0 t, U v*q v)) =
    ((3/4)*aₜ*L)*(∫ v in Ioc 0 t, U v*q v) by ring,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hUQ.const_mul ((3/4)*aₜ*L)) (hQV.const_mul ((3/4)*aₜ))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v _
  simp only [ColumnDecoupling.raw, L, U, Decoupling.densityBank, one_mul,
    Decoupling.scaleDensity, Decoupling.density, impulse, V, I, q, aₜ]
  ring

end Feedback.MatrixRun
