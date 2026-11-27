import Feedback.PaperMoments
import Feedback.RawConvolutionBridge
import Feedback.PaperGateMass

/-! Boundary terms from the same initialized slope filter in the raw two-time
inequality. All times use the physical clock of the original run. -/
open MeasureTheory Set
open scoped Interval BigOperators
noncomputable section
namespace Feedback.MatrixRun
variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

/-- Coefficient multiplying the best column payoff before kernel decoupling. -/
def rawAnchorCoefficient (t : ℝ) : ℝ := heldSlope c z t * paperFirstMoment c z t

/-- The initialization of the actual slope filters accounts for the entire
difference between the future coefficient and the two-time slope mass. -/
theorem rawAnchorCoefficient_sub_source (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {t : ℝ} (ht : 0 ≤ t) :
    rawAnchorCoefficient c z t - paperSourceSlopeMass c z t =
      (heldSlope c z t / c.K) * ∑ k : Fin c.K, momentGate c z k t *
        (Real.exp (-paperRate k.val * t) * timeMean c.S (heldSlope c z)) := by
  unfold rawAnchorCoefficient paperFirstMoment paperSourceSlopeMass
  rw [← intervalIntegral.integral_of_le ht, kernel_integral_against _ _ _ ht
    (heldSlope_intervalIntegrable c z hs hs' 0 t)]
  simp only [paperBranch, ← filterConvolution_eq_expFilter, filterConvolution, mul_add,
    Finset.sum_add_distrib]
  ring

/-- Uniform over the column selected at the observation time. -/
theorem rawAnchor_remainder_bounds (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    let L := (rawAnchorCoefficient c z t - paperSourceSlopeMass c z t) *
      (payoffScale s * rowPay z.anchor (fun i => z.C i j) / 4)
    0 ≤ L ∧ L ≤ 12*Real.exp (-paperRate (c.K-1)*t) := by
  dsimp only
  rw [rawAnchorCoefficient_sub_source c z hs hs' ht]
  let μ := timeMean c.S (heldSlope c z)
  let D := Real.exp (-paperRate (c.K-1)*t)
  have ha := heldSlope_range c z hs hs' t
  have hμ := heldSlope_mean_range c z hs hs'
  have hk := payoffScale_bounds hs hs'
  have hC := rowPay_bounds _ _ z.anchorMix (fun i => z.Cunit i j)
  let w := payoffScale s * rowPay z.anchor (fun i => z.C i j) / 4
  have hw0 : 0 ≤ w := by unfold w; positivity [hk.1, hC.1]
  have hw1 : w ≤ 1/4 := by
    unfold w
    have h := mul_le_mul hk.2 hC.2 hC.1 zero_le_one
    linarith
  have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith [hμ.1]
  have hμ4 : μ ≤ 4 := hμ.2
  have hK : (0:ℝ) < c.K := Nat.cast_pos.mpr c.K_pos
  have hsum0 : 0 ≤ ∑ k : Fin c.K, momentGate c z k t * (Real.exp (-paperRate k.val*t)*μ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (momentGate_range c z k t).1
      (mul_nonneg (Real.exp_pos _).le hμ0)
  have hp (k : Fin c.K) : Real.exp (-paperRate k.val*t) ≤ D := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ ht
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k.val ≤ c.K-1 by omega)
  have hsum : (∑ k : Fin c.K, momentGate c z k t * (Real.exp (-paperRate k.val*t)*μ))
      ≤ (c.K : ℝ)*(12*D) := by
    calc
      _ ≤ ∑ _k : Fin c.K, 3*(D*4) := Finset.sum_le_sum fun k _ =>
        mul_le_mul (momentGate_range c z k t).2
          (mul_le_mul (hp k) hμ4 hμ0 (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le hμ0) (by norm_num)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h0 := mul_nonneg (div_nonneg ha.1 hK.le) hsum0
  refine ⟨mul_nonneg h0 hw0, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hsum (div_nonneg ha.1 hK.le)
  change _ ≤ 12*D
  have hc : heldSlope c z t / c.K * ((c.K:ℝ)*(12*D)) = heldSlope c z t*(12*D) := by
    field_simp
  rw [hc] at h1
  have hD : 0 < D := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ 12*D by positivity)
  exact (mul_le_mul (h1.trans h2) hw1 hw0 (by positivity)).trans (by linarith)

/-- The slowest exponential averaged over the whole physical horizon. -/
theorem mean_slowest_exp_le :
    timeMean c.S (fun t => Real.exp (-paperRate (c.K-1)*t)) ≤ ErrorLedger.h₀ c := by
  let k : Fin c.K := ⟨c.K-1, by have := c.K_pos; omega⟩
  let d := paperRate k.val
  have hd : 0 < d := paperRate_pos _
  have hmass := impulse_mass d 0 c.S
  simp only [impulse, sub_zero,intervalIntegral.integral_const_mul] at hmass
  have h := paperRate_boundary c k
  change 1/(c.S*d) ≤ _ at h
  apply le_trans _ h
  unfold timeMean
  change (∫ t in (0:ℝ)..c.S, Real.exp (-d*t))/c.S ≤ 1/(c.S*d)
  apply (div_le_div_iff₀ c.S_pos (mul_pos c.S_pos hd)).mpr
  have hle : d*(∫ t in (0:ℝ)..c.S, Real.exp (-d*t)) ≤ 1 := by
    linarith [Real.exp_pos (-d*c.S)]
  nlinarith only [mul_le_mul_of_nonneg_right hle c.S_pos.le]

private theorem mean_slowest_majorant (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Ioc 0 c.S, 0 ≤ f t ∧ f t ≤ C*Real.exp (-paperRate (c.K-1)*t)) :
    timeMean c.S f ≤ C*ErrorLedger.h₀ c := by
  have hc : Continuous (fun t : ℝ => C*Real.exp (-paperRate (c.K-1)*t)) := by fun_prop
  have hi := mean_slowest_exp_le c
  unfold timeMean at hi ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_left hi hC)
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  apply div_le_div_of_nonneg_right _ c.S_pos.le
  rw [intervalIntegral.integral_of_le c.S_pos.le, intervalIntegral.integral_of_le c.S_pos.le]
  apply integral_mono_of_nonneg _ (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) _
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 c.S) measurableSet_Ioc] with t ht
    exact (h t ht).1
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 c.S) measurableSet_Ioc] with t ht
    exact (h t ht).2

/-- The actual anchor term, tested at any observation-time column. -/
theorem mean_rawAnchor_remainder_le (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) :
    timeMean c.S (fun t => (rawAnchorCoefficient c z t - paperSourceSlopeMass c z t) *
      (payoffScale s * rowPay z.anchor (fun i => z.C i (pick t))/4)) ≤ 12*ErrorLedger.h₀ c :=
  mean_slowest_majorant c _ (by norm_num)
    (fun t ht => rawAnchor_remainder_bounds c z hs hs' (pick t) ht.1.le)

/-- The gate mass and the ranges of the held slope and its filters bound
the coefficient of the initial column payoff by 24. -/
theorem rawAnchorCoefficient_bounds (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    {t : ℝ} (ht : 0 ≤ t) : rawAnchorCoefficient c z t ∈ Icc 0 24 := by
  have hmass : (∑ k, momentGate c z k t) ≤ (3/2:ℝ)*c.K := paperGate_sum_le c _ t
  have hK : (0:ℝ)<c.K := Nat.cast_pos.mpr c.K_pos
  have hg := momentGate_range c z
  have hA (k : Fin c.K) := paperBranch_range c z hs hs' k.val ht
  have h0 : 0 ≤ ∑ k, momentGate c z k t * paperBranch c z k.val t :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hg k t).1 (by linarith [(hA k).1]))
  have hu : (∑ k, momentGate c z k t * paperBranch c z k.val t) ≤ (∑ k, momentGate c z k t)*4 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hA k).2 (hg k t).1)
  have h6 : (∑ k, momentGate c z k t * paperBranch c z k.val t)/(c.K:ℝ) ≤ 6 :=
    (div_le_iff₀ hK).mpr (by linarith only [hu,hmass])
  have ha := heldSlope_range c z hs hs' t
  exact ⟨mul_nonneg ha.1 (div_nonneg h0 hK.le), by
    change heldSlope c z t * _ ≤ 24
    exact (mul_le_mul ha.2 h6 (div_nonneg h0 hK.le) (by norm_num)).trans (by norm_num)⟩

/-- Residual memory of the initial column strategies in the positive
best-response term after shifting the future gate to source time. -/
theorem mean_rawAnchor_initialTransient_le (hs : 99/500 ≤ s) (hs' : s ≤ 1/5)
    (pick : ℝ → Fin n) :
    timeMean c.S (fun t => rawAnchorCoefficient c z t * payoffScale s *
      initialTransient c z (fun i => z.C i (pick t)) t) ≤ 18*ErrorLedger.h₀ c := by
  apply mean_slowest_majorant c _ (by norm_num)
  intro t ht
  have hf := rawAnchorCoefficient_bounds c z hs hs' ht.1.le
  have hk := payoffScale_bounds hs hs'
  have htr := initialTransient_bounds c z (fun i => z.C i (pick t)) (fun i => z.Cunit i (pick t)) t ht.1.le
  refine ⟨mul_nonneg (mul_nonneg hf.1 hk.1.le) htr.1, ?_⟩
  have hC := mul_le_mul hf.2 hk.2 hk.1.le (by norm_num : (0:ℝ) ≤ 24)
  have h := mul_le_mul hC htr.2 htr.1 (by norm_num : (0:ℝ) ≤ 24*1)
  change _ ≤ 18*Real.exp (-((1/64:ℝ)^(c.K-1))*t)
  linarith only [h]

end Feedback.MatrixRun



