import Feedback.Decoupling
import Feedback.DecouplingRow
import Feedback.DecouplingGate

/-! Source-time replacement for the row kernel of an actual failed matrix
run. The error has a uniform finite-horizon slice bound, before averaging
over observation times or choosing a future column. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.Decoupling

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

def gateAt (t : ℝ) (i : Fin c.K) := paperGate c (z.paperBranch c (paperBuffer c)) i t

def rawRowKernel (t v : ℝ) := z.heldSlope c t *
  (densityBank (gateAt c z t) (t-v) - (3/4)*(∫ u in (0:ℝ)..(t-v),
    densityBank (gateAt c z t) (t-v-u) * densityBank (fun _ : Fin c.K => 1) u))

def sourceRowKernel (t v : ℝ) := z.heldSlope c t *
  densityBank (fun i => runRow c z i v) (t-v)

def shiftEnvelope (c : Clock) (i : Fin c.K) (u : ℝ) :=
  (9/(4*(c.K:ℝ)) + gateDerivativeBound c i (paperRate (paperBuffer c))*u)*scaleDensity i.val u

def rowError (t v : ℝ) := 3*|weightedRowResidual (gateAt c z t) (t-v)| +
  4*((∑ i, shiftEnvelope c i (t-v))/(c.K:ℝ))

private theorem rateBound_nonneg (c : Clock) (i : Fin c.K) :
    0 ≤ gateDerivativeBound c i (paperRate (paperBuffer c)) := by
  unfold gateDerivativeBound
  split
  · exact mul_nonneg (by norm_num) (paperRate_pos _).le
  · exact le_rfl

private theorem shiftEnvelope_nonneg (c : Clock) (i : Fin c.K) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ shiftEnvelope c i u := mul_nonneg (add_nonneg (by positivity)
      (mul_nonneg (rateBound_nonneg ..) hu)) (density_nonneg (paperRate_pos _).le _)

theorem rowError_nonneg {t v : ℝ} (hv : v ≤ t) : 0 ≤ rowError c z t v := by
  exact add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
    (mul_nonneg (by norm_num) (div_nonneg
      (Finset.sum_nonneg fun i _ => shiftEnvelope_nonneg c i (sub_nonneg.mpr hv)) (Nat.cast_nonneg _)))

theorem rawRow_le_source (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) {t v : ℝ}
    (ht : t ∈ Icc 0 c.S) (hv : v ∈ Icc 0 t) :
    rawRowKernel c z t v ≤ sourceRowKernel c z t v + rowError c z t v := by
  let w := gateAt c z t
  let u := t-v
  let a := z.heldSlope c t
  have ha := z.heldSlope_range c hs hs' t
  have hp (i : Fin c.K) : rowCoeff w i ≤ runRow c z i v +
      (9/(4*(c.K:ℝ)) + gateDerivativeBound c i (paperRate (paperBuffer c))*u) := by
    have h := DecouplingGate.paper_eta_le_row c (z.paperBranch c (paperBuffer c)) t i
    change rowCoeff w i ≤ runRow c z i t + _ at h
    have hd := (abs_le.mp (runRow_change c z hs hs' i ht ⟨hv.1,hv.2.trans ht.2⟩)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hv.2)] at hd
    have ht' : (if i.val < 2*c.K/3 then 0 else 9/(4*(c.K:ℝ))) ≤ 9/(4*(c.K:ℝ)) := by
      split <;> first | positivity | exact le_rfl
    dsimp only [u]
    linarith only [h,hd,ht']
  have hbank : densityBank (rowCoeff w) u ≤ densityBank (fun i => runRow c z i v) u +
      (∑ i, shiftEnvelope c i u)/(c.K:ℝ) := by
    unfold densityBank
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    simpa only [add_mul, shiftEnvelope, scaleDensity, paperRate] using
      mul_le_mul_of_nonneg_right (hp i) (density_nonneg (paperRate_pos i.val).le u)
  have he : 0 ≤ (∑ i, shiftEnvelope c i u)/(c.K:ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => shiftEnvelope_nonneg c i (sub_nonneg.mpr hv.2))) (by positivity)
  have hr := mul_le_mul_of_nonneg_left (le_abs_self (weightedRowResidual w u)) (by norm_num : (0:ℝ) ≤ 3/4)
  have hg := mul_le_mul_of_nonneg_left (add_le_add hbank hr) ha.1
  have hshift := mul_le_mul_of_nonneg_right ha.2 he
  have hres := mul_le_mul_of_nonneg_right ha.2
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (abs_nonneg (weightedRowResidual w u)))
  change a*(_ - _) ≤ _
  rw [rowKernel_eq c.K_pos]
  change a*(densityBank (rowCoeff w) u + 3/4*weightedRowResidual w u) ≤
    a*densityBank (fun i => runRow c z i v) u +
      (3*|weightedRowResidual w u| + 4*((∑ i, shiftEnvelope c i u)/c.K))
  change a*_ ≤ a*_ at hg
  change a*_ ≤ _ at hshift hres
  linarith only [hg,hshift,hres]

private theorem shiftEnvelope_continuous (c : Clock) (i : Fin c.K) :
    Continuous (shiftEnvelope c i) :=
  (continuous_const.add (continuous_const.mul continuous_id)).mul (continuous_density _)

theorem rowError_continuous (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    Continuous (Function.uncurry (rowError c z)) := by
  let g := paperGate c (z.paperBranch c (paperBuffer c))
  have hg (i : Fin c.K) : Continuous (g i) := by
    unfold g paperGate
    split
    · exact continuous_const.mul (paperGateFactor_lipschitz.continuous.comp
        (z.paperBranch_continuous c hs hs' _))
    · exact continuous_const
  exact (continuous_const.mul (weightedRowResidual_continuous_joint g hg).abs).add
    (continuous_const.mul ((continuous_finsetSum _ fun i _ =>
      (shiftEnvelope_continuous c i).comp (continuous_fst.sub continuous_snd)).div_const _))

theorem rowError_mean_integrable (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    IntervalIntegrable (fun t => ∫ v in (0:ℝ)..t, rowError c z t v) volume 0 c.S :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (rowError_continuous c z hs hs') continuous_id).intervalIntegrable _ _

private theorem shiftEnvelope_integral (c : Clock) (i : Fin c.K) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0:ℝ)..t, shiftEnvelope c i u) ≤ 9/(4*(c.K:ℝ)) + 3*ErrorLedger.h₁ := by
  let α := paperRate i.val
  let D := gateDerivativeBound c i (paperRate (paperBuffer c))
  have hα : 0 < α := paperRate_pos _
  have hD : 0 ≤ D := rateBound_nonneg c i
  have hratio : D/α ≤ 3*ErrorLedger.h₁ := by
    by_cases hi : i.val < 2*c.K/3
    · simp only [D,gateDerivativeBound,if_pos hi,α]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (paperRate_buffer_ratio c i hi) (by norm_num)
    · simp [D,gateDerivativeBound,hi, ErrorLedger.h₁]
  have hd := continuous_density α
  have he (u : ℝ) : shiftEnvelope c i u =
      (9/(4*(c.K:ℝ)))*density α u + D*(u*density α u) := by
    dsimp [shiftEnvelope,scaleDensity,α,D,paperRate]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (f := fun u => (9/(4*(c.K:ℝ)))*density α u)
      (g := fun u => D*(u*density α u)) ((continuous_const.mul hd).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.mul hd)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hmass : (∫ u in (0:ℝ)..t, density α u) ≤ 1 := by
    rw [density_integral]; linarith [Real.exp_pos (-α*t)]
  have hm : (∫ u in (0:ℝ)..t, u*density α u) ≤ 1/α := by
    simpa only [density,impulse,sub_zero] using lag_first_moment hα ht
  have hterm := mul_le_mul_of_nonneg_left hmass (by positivity : (0:ℝ) ≤ 9/(4*(c.K:ℝ)))
  have hterm' := mul_le_mul_of_nonneg_left hm hD
  rw [← div_eq_mul_one_div] at hterm'
  linarith only [hterm,hterm',hratio]

/-- Stronger slice estimate than the published 41/K+12 h₁ mean bound. -/
theorem rowError_slice {t : ℝ} (ht : 0 ≤ t) :
    (∫ v in (0:ℝ)..t, rowError c z t v) ≤ 21/(c.K:ℝ) + 12*ErrorLedger.h₁ := by
  let w := gateAt c z t
  have hR := (weightedRowResidual_continuous w).abs
  let F := fun u => ∑ i, shiftEnvelope c i u
  have hc : Continuous F := continuous_finsetSum _ fun i _ => shiftEnvelope_continuous c i
  change (∫ v in (0:ℝ)..t, 3*|weightedRowResidual w (t-v)| + 4*(F (t-v)/c.K)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left (fun u => 3*|weightedRowResidual w u| + 4*(F u/c.K)),
    sub_self,sub_zero, intervalIntegral.integral_add (f := fun u => 3*|weightedRowResidual w u|)
      (g := fun u => 4*(F u/c.K)) ((continuous_const.mul hR).intervalIntegrable _ _)
      ((continuous_const.mul (hc.div_const _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_div]
  have hw (i : Fin c.K) : |w i| ≤ 3 := by
    obtain ⟨h₀,h₁⟩ := paperGate_range c (z.paperBranch c (paperBuffer c)) i t
    exact (abs_of_nonneg h₀).trans_le h₁
  have h := weightedRowResidual_integral c.K_pos w hw ht
  have hi : (∫ u in (0:ℝ)..t, F u) ≤ (c.K:ℝ)*(9/(4*(c.K:ℝ)) + 3*ErrorLedger.h₁) := by
    dsimp only [F]
    rw [intervalIntegral.integral_finsetSum (fun i _ => (shiftEnvelope_continuous c i).intervalIntegrable _ _)]
    calc
      _ ≤ ∑ _i : Fin c.K, (9/(4*(c.K:ℝ))+3*ErrorLedger.h₁) :=
        Finset.sum_le_sum (fun i _ => shiftEnvelope_integral c i ht)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hK : 0 < (c.K:ℝ) := Nat.cast_pos.mpr c.K_pos
  have bound := (div_le_iff₀ hK).mpr (hi.trans_eq (mul_comm ..))
  calc
    _ ≤ 3*(4/(c.K:ℝ))+4*(9/(4*(c.K:ℝ))+3*ErrorLedger.h₁) := by
      linarith only [h,bound]
    _ = _ := by field_simp; ring

theorem paper_row_kernel_E1 (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    (∀ t ∈ Icc 0 c.S, ∀ v ∈ Icc 0 t, rawRowKernel c z t v ≤
       sourceRowKernel c z t v + rowError c z t v) ∧
    (∫ t in (0:ℝ)..c.S, ∫ v in (0:ℝ)..t, |rowError c z t v|)/c.S ≤
      21/(c.K:ℝ) + 12*ErrorLedger.h₁ := by
  refine ⟨fun _ ht _ hv => rawRow_le_source c z hs hs' ht hv, ?_⟩
  let D := 21/(c.K:ℝ) + 12*ErrorLedger.h₁
  let F := fun t : ℝ => ∫ v in (0:ℝ)..t, |rowError c z t v|
  have hbound (t : ℝ) (ht : t ∈ Ioc 0 c.S) : F t ≤ D := by
    have h := intervalIntegral.integral_congr (μ := volume) (a := (0:ℝ)) (b := t)
      (f := fun v => |rowError c z t v|) (g := rowError c z t)
      (fun x hx => abs_of_nonneg (rowError_nonneg c z ((uIcc_of_le ht.1.le ▸ hx).2)))
    exact h.trans_le (rowError_slice c z ht.1.le)
  have hpos (t : ℝ) (ht : t ∈ Ioc 0 c.S) : 0 ≤ F t :=
    intervalIntegral.integral_nonneg ht.1.le (fun _ _ => abs_nonneg _)
  change (∫ t in (0:ℝ)..c.S, F t)/c.S ≤ D
  rw [intervalIntegral.integral_of_le c.S_pos.le]
  apply (div_le_iff₀ c.S_pos).mpr
  calc
    _ ≤ ∫ _ in Ioc (0:ℝ) c.S, D := by
      apply integral_mono_of_nonneg _ (by simp) _ <;>
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) c.S) measurableSet_Ioc] with t ht
      · exact hpos t ht
      · exact hbound t ht
    _ = _ := by simp [Real.volume_real_Ioc,max_eq_left c.S_pos.le,mul_comm]

end Feedback.Decoupling
