import Feedback.Failure
import Feedback.Kernel

/-! Freezing the scale gate in the maximum column-payoff term.
The estimate keeps the gate and forcing at their original times until after
integrating the change in the gate against its own branch kernel. -/
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.RawMaxTransfer
noncomputable section

/-- First lag moment on a source-dependent, finite time interval. -/
theorem first_lag_interval {α v S : ℝ} (hα : 0 < α) (hv : v ≤ S) :
    (∫ t in v..S, (t-v) * impulse α v t) ≤ 1/α := by
  let F (t : ℝ) := -(t-v+1/α)*Real.exp (-α*(t-v))
  have der (t : ℝ) : HasDerivAt F ((t-v)*impulse α v t) t := by
    have hh := ((((hasDerivAt_id t).sub_const v).add_const (1/α)).neg).mul
      ((((hasDerivAt_id t).sub_const v).const_mul (-α)).exp)
    convert hh using 1 <;> first | rfl | (simp [impulse]; field_simp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := v) (b := S)
    (fun t _ => der t) (Continuous.intervalIntegrable (by unfold impulse; fun_prop) _ _)
  rw [h]
  simp only [F,sub_self,mul_zero,Real.exp_zero,zero_add,mul_one,sub_neg_eq_add]
  linarith only [mul_nonneg (add_nonneg (sub_nonneg.mpr hv) (one_div_pos.mpr hα).le)
    (Real.exp_pos (-α*(S-v))).le]

/-- The unnormalized integral along one future branch. The gate is sampled
at the observation; the comparison samples it at the source. -/
theorem freeze_one {α D v S : ℝ} (hα : 0 < α) (hD : 0 ≤ D) (hv : v ≤ S)
    (a g : ℝ → ℝ) (ha : IntervalIntegrable a volume v S) (hg : Continuous g)
    (har : ∀ t ∈ Icc v S, a t ∈ Icc 0 4)
    (hlip : ∀ t ∈ Icc v S, g t - g v ≤ D*(t-v)) :
    (∫ t in v..S, impulse α v t * (a t * g t)) ≤
      g v * (∫ t in v..S, impulse α v t * a t) + 4*(D/α) := by
  have hi : Continuous (fun t => impulse α v t) := by unfold impulse; fun_prop
  have ha' := ha.continuousOn_mul hi.continuousOn
  have hlag : Continuous (fun t => (t-v)*impulse α v t) :=
    (continuous_id.sub continuous_const).mul hi
  calc
    _ ≤ ∫ t in v..S, g v * (impulse α v t * a t) + (4*D)*((t-v)*impulse α v t) := by
      apply intervalIntegral.integral_mono_on hv
        ((ha.mul_continuousOn hg.continuousOn).continuousOn_mul hi.continuousOn)
        ((ha'.const_mul _).add ((hlag.intervalIntegrable _ _).const_mul _))
      intro t ht
      have hk : 0 ≤ impulse α v t := mul_nonneg hα.le (Real.exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_left (hlip t ht) (har t ht).1
      have h2 := mul_le_mul_of_nonneg_right (har t ht).2 (mul_nonneg hD (sub_nonneg.mpr ht.1))
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hk
      linarith only [h3]
    _ ≤ _ := by
      rw [intervalIntegral.integral_add (ha'.const_mul _)
        ((hlag.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      have hlag' := mul_le_mul_of_nonneg_left (first_lag_interval hα hv)
        (show 0 ≤ 4*D by positivity)
      rw [show 4*D*(1/α) = 4*(D/α) by ring] at hlag'
      linarith only [hlag']

/-- Finite scales and the physical clock can supply the slope field, the
tracked forward/backward pair and the gate's rate ratio. All errors are
charged after averaging over the source time and the scales. -/
theorem mean_transfer {K : ℕ} {S H₁ Δ : ℝ} (hK : 0 < K) (hS : 0 < S)
    (a h : ℝ → ℝ) (g A : Fin K → ℝ → ℝ) (α D : Fin K → ℝ)
    (ha : ∀ l r, IntervalIntegrable a volume l r) (hh : IntervalIntegrable h volume 0 S)
    (har : ∀ t ∈ Icc 0 S, a t ∈ Icc 0 4) (hhr : ∀ t ∈ Icc 0 S, h t ∈ Icc 0 4)
    (hg : ∀ k, Continuous (g k)) (hgr : ∀ k, ∀ t ∈ Icc 0 S, g k t ∈ Icc 0 3)
    (hA : ∀ k, Continuous (A k)) (hα : ∀ k, 0 < α k) (hD : ∀ k, 0 ≤ D k)
    (hratio : ∀ k, D k / α k ≤ 3*H₁)
    (hgate : ∀ k, ∀ v ∈ Icc 0 S, ∀ t ∈ Icc v S, g k t - g k v ≤ D k*(t-v))
    (B : Fin K → ℝ → ℝ) (hB : ∀ k, Continuous (B k))
    (hback : ∀ k v, B k v = ∫ t in v..S, impulse (α k) v t * a t)
    (htrack : (∑ k, timeMean S (fun v => |B k v-A k v|)) / K ≤ Δ) :
    (∑ k, timeMean S (fun v => h v * ∫ t in v..S, impulse (α k) v t * (a t*g k t))) / K ≤
      (∑ k, timeMean S (fun v => h v * (g k v*A k v))) / K + 48*H₁ + 12*Δ := by
  let main (k : Fin K) (v : ℝ) := h v * (g k v * A k v)
  let err (k : Fin K) (v : ℝ) := |B k v-A k v|
  have per (k : Fin K) :
      timeMean S (fun v => h v * ∫ t in v..S, impulse (α k) v t * (a t*g k t)) ≤
      timeMean S (main k) + 48*H₁ + 12*timeMean S (err k) := by
    have ie : IntervalIntegrable (err k) volume 0 S := ((hB k).sub (hA k)).abs.intervalIntegrable ..
    have im : IntervalIntegrable (main k) volume 0 S := hh.mul_continuousOn ((hg k).mul (hA k)).continuousOn
    have upper (v : ℝ) (hv : v ∈ Icc 0 S) :
        h v * (∫ t in v..S, impulse (α k) v t * (a t * g k t)) ≤
          main k v + 48*H₁ + 12*err k v := by
      have h0 := freeze_one (hα k) (hD k) hv.2 a (g k) (ha v S) (hg k)
        (fun t ht => har t ⟨hv.1.trans ht.1,ht.2⟩) (hgate k v hv)
      rw [← hback] at h0
      have h1 := mul_le_mul_of_nonneg_left h0 (hhr v hv).1
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self (B k v-A k v))
        (mul_nonneg (hhr v hv).1 (hgr k v hv).1)
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul (hhr v hv).2 (hgr k v hv).2 (hgr k v hv).1 (by norm_num)) (abs_nonneg (B k v-A k v))
      have h4 := mul_le_mul_of_nonneg_right (hhr v hv).2
        (show 0 ≤ 4*(D k/α k) by positivity [hD k, hα k])
      dsimp only [main,err]
      linarith only [h1,h2,h3,h4,hratio k]
    let R (v : ℝ) := main k v + 48*H₁ + 12*err k v
    have ir : IntervalIntegrable R volume 0 S :=
      (im.add intervalIntegrable_const).add (ie.const_mul 12)
    have comp : (∫ v in (0:ℝ)..S, h v * ∫ t in v..S, impulse (α k) v t * (a t * g k t)) ≤
        ∫ v in (0:ℝ)..S, R v := by
      rw [intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_of_le hS.le]
      apply integral_mono_of_nonneg _ ir.1 _
      · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 S) measurableSet_Ioc] with v hv
        apply mul_nonneg (hhr v (Ioc_subset_Icc_self hv)).1
        exact intervalIntegral.integral_nonneg hv.2 (fun t ht =>
          mul_nonneg (mul_nonneg (hα k).le (Real.exp_pos _).le)
            (mul_nonneg (har t ⟨hv.1.le.trans ht.1,ht.2⟩).1 (hgr k t ⟨hv.1.le.trans ht.1,ht.2⟩).1))
      · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 S) measurableSet_Ioc] with v hv
        exact upper v (Ioc_subset_Icc_self hv)
    have he : (∫ v in (0:ℝ)..S, R v) / S =
        timeMean S (main k) + 48*H₁ + 12*timeMean S (err k) := by
      dsimp only [R,timeMean]
      rw [intervalIntegral.integral_add (im.add intervalIntegrable_const) (ie.const_mul 12),
        intervalIntegral.integral_add im intervalIntegrable_const, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul]
      simp only [sub_zero,smul_eq_mul,add_div,mul_div_assoc]
      field_simp [hS.ne']
    exact (div_le_div_of_nonneg_right comp hS.le).trans_eq he
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => per k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at hs
  have hscale := div_le_div_of_nonneg_right hs hk.le
  simp only [add_div,mul_div_assoc, mul_div_cancel_left₀ _ hk.ne'] at hscale
  change _ ≤ (∑ k, timeMean S (main k)) / K + _ + _
  change (∑ k, timeMean S (err k))/K ≤ Δ at htrack
  have hcost : (∑ k, 12 * timeMean S (err k)) = 12 * ∑ k, timeMean S (err k) := by
    rw [Finset.mul_sum]
  rw [hcost,mul_div_assoc] at hscale
  linarith only [hscale,htrack]

end
end Feedback.RawMaxTransfer

