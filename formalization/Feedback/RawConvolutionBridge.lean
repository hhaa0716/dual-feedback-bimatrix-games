import Feedback.RawSignal

/-! Expanded physical-time payoffs of the actual continuous center.
The cap on the held round index only affects a possible endpoint of each
causal integral. The lower limit is the algorithm's actual starting time. -/

noncomputable section
open MeasureTheory Set
open scoped Interval
namespace Feedback.MatrixRun

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem physicalIndex_eq_floor {v : ℝ} (hv : v < c.S) (hv₀ : 0 ≤ v) :
    physicalIndex c v = ⌊v / c.h⌋₊ := by
  have hT : (c.T:ℝ)*c.h = c.S := by
    unfold Clock.h
    field_simp [(Nat.cast_pos (α := ℝ)).mpr c.T_pos |>.ne']
  have hfloor : ⌊v / c.h⌋₊ < c.T :=
    (Nat.floor_lt (div_nonneg hv₀ c.h_pos.le)).mpr ((div_lt_iff₀ c.h_pos).mpr (hT ▸ hv))
  exact min_eq_left (by omega)

/-- Projection of the actual first-LP feedback row held at physical time v. -/
def heldRowSignal (a : Fin m → ℝ) (v : ℝ) : ℝ :=
  rowPay (feedbackRow s (z.firstDual (physicalIndex c v))) a

theorem heldRowSignal_measurable (a : Fin m → ℝ) : Measurable (heldRowSignal c z a) :=
  (measurable_of_countable (fun i : ℕ => rowPay (feedbackRow s (z.firstDual i)) a)).comp
    (physicalIndex_measurable c)

theorem heldRowSignal_mem (hs : 0 < s) (hs' : s ≤ 1/2)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (v : ℝ) :
    heldRowSignal c z a v ∈ Icc 0 1 :=
  rowPay_bounds _ _ (feedbackRow_mix s _ hs hs') ha

/-- The part that remembers the initial filter rows. -/
def initialTransient (a : Fin m → ℝ) (t : ℝ) : ℝ :=
  3/(4*(c.K:ℝ)) * ∑ k : Fin c.K, Real.exp (-((1/64:ℝ)^k.val)*t) * rowPay (z.branch k.val 0) a

/-- Average of the genuine causal filter outputs, with the anchor factor 3/4. -/
def causalPayoff (a : Fin m → ℝ) (t : ℝ) : ℝ :=
  3/(4*(c.K:ℝ)) * ∑ k : Fin c.K, ∫ v in Ioc 0 t,
    impulse ((1/64:ℝ)^k.val) v t * heldRowSignal c z a v

/-- The full decomposition holds at both endpoints and throughout every
executed time cell, including when the best column changes. -/
theorem physicalCenter_expanded (hs : 0 < s) (hs' : s ≤ 1/2)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 c.S) :
    rowPay (physicalCenter c z t) a =
      rowPay z.anchor a / 4 + initialTransient c z a t + causalPayoff c z a t := by
  have hexp (k : Fin c.K) :
      filterConvolution ((1/64:ℝ)^k.val) (rowPay (z.branch k.val 0) a)
          (cellSignal c.h (fun i => rowPay (feedbackRow s (z.firstDual i)) a)) t =
      Real.exp (-((1/64:ℝ)^k.val)*t)*rowPay (z.branch k.val 0) a +
        ∫ v in Ioc 0 t, impulse ((1/64:ℝ)^k.val) v t * heldRowSignal c z a v := by
    unfold filterConvolution
    rw [← intervalIntegral.integral_of_le ht.1]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro v hv
    simp only [heldRowSignal, cellSignal, physicalIndex_eq_floor c (hv.2.trans_le ht.2) hv.1.le]
  rw [physicalCenter_convolution c z hs hs' a ha t ht]
  simp_rw [hexp]
  rw [Finset.sum_add_distrib]
  unfold initialTransient causalPayoff
  ring

/-- The same identity for any of the game's columns after payoff rescaling,
with the scale included inside the causal integral on its source axis. -/
theorem physicalBase_scaled_convolution (hs : 0 < s) (hs' : s ≤ 1/2)
    (A : Fin m → Fin n → ℝ) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (j : Fin n) (t : ℝ) (ht : t ∈ Icc 0 c.S) :
    payoffScale s * WeightedTest.base A (physicalCenter c z t) j =
      payoffScale s * WeightedTest.base A z.anchor j / 4 +
      payoffScale s * initialTransient c z (fun i => A i j) t +
      3/(4*(c.K:ℝ)) * ∑ k : Fin c.K, ∫ v in Ioc 0 t, impulse ((1/64:ℝ)^k.val) v t *
        (payoffScale s * heldRowSignal c z (fun i => A i j) v) := by
  let a := fun i => A i j
  have factor (k : Fin c.K) :
      (∫ v in Ioc 0 t, impulse ((1/64:ℝ)^k.val) v t * (payoffScale s * heldRowSignal c z a v)) =
      payoffScale s * ∫ v in Ioc 0 t, impulse ((1/64:ℝ)^k.val) v t * heldRowSignal c z a v := by
    rw [← integral_const_mul]
    congr 1
    funext v
    ring
  change payoffScale s * rowPay (physicalCenter c z t) a =
    payoffScale s * rowPay z.anchor a / 4 + payoffScale s * initialTransient c z a t + _
  rw [physicalCenter_expanded c z hs hs' a (fun i => hA i j) t ht]
  change _ = _ + _ + 3/(4*(c.K:ℝ)) * ∑ k : Fin c.K, ∫ v in Ioc 0 t,
    impulse ((1/64:ℝ)^k.val) v t * (payoffScale s * heldRowSignal c z a v)
  simp_rw [factor]
  rw [← Finset.mul_sum]
  unfold causalPayoff
  ring

/-- The slowest branch bounds every memory of the initial rows uniformly
over the tested payoff columns. -/
theorem initialTransient_bounds (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ initialTransient c z a t ∧
    initialTransient c z a t ≤ (3/4)*Real.exp (-((1/64:ℝ)^(c.K-1))*t) := by
  let d := (1/64:ℝ)^(c.K-1)
  have hpos : 0 ≤ 3/(4*(c.K:ℝ)) := by positivity
  have hx (k : Fin c.K) := rowPay_bounds _ a (z.branchMix k.val k.isLt 0) ha
  unfold initialTransient
  constructor
  · exact mul_nonneg hpos (Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (hx k).1)
  · have hdecay (k : Fin c.K) : Real.exp (-((1/64:ℝ)^k.val)*t) ≤ Real.exp (-d*t) := by
      have hk : k.val ≤ c.K-1 := by have := k.isLt; omega
      have hpow : d ≤ (1/64:ℝ)^k.val := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hpow) ht)
    calc
      _ ≤ 3/(4*(c.K:ℝ)) * ∑ _k : Fin c.K, Real.exp (-d*t) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          (mul_le_of_le_one_right (Real.exp_pos _).le (hx k).2).trans (hdecay k)) hpos
      _ = _ := by
        have hk : (c.K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.K_pos.ne'
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
        field_simp

/-- Exact finite-horizon initial-memory allowance, for any measurable
observation-time selector on this game's columns. -/
theorem mean_initialTransient_le (A : Fin m → Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (pick : ℝ → Fin n) (hpick : Measurable pick) :
    timeMean c.S (fun t => initialTransient c z (fun i => A i (pick t)) t)
      ≤ (3/4) * ErrorLedger.h₀ c := by
  let d := (1/64:ℝ)^(c.K-1)
  have hd : 0 < d := by dsimp [d]; positivity
  let f (t : ℝ) := initialTransient c z (fun i => A i (pick t)) t
  have hm : Measurable f := by
    unfold f initialTransient
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro k _
    refine ((by fun_prop : Measurable (fun t : ℝ => Real.exp (-((1/64:ℝ)^k.val)*t)))).mul ?_
    exact (measurable_of_finite (fun j : Fin n => rowPay (z.branch k.val 0) (fun i => A i j))).comp hpick
  have hb (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t ∧ f t ≤ (3/4)*Real.exp (-d*t) :=
    initialTransient_bounds c z _ (fun i => hA i (pick t)) t ht
  have hcont : Continuous (fun t : ℝ => (3/4:ℝ)*Real.exp (-d*t)) := by fun_prop
  have hint : IntervalIntegrable f volume 0 c.S := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le c.S_pos.le).mpr
    apply IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hle := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) ht.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb t ht.1.le).1]
    linarith only [(hb t ht.1.le).2,hle]
  have hi := intervalIntegral.integral_mono_on c.S_pos.le hint (hcont.intervalIntegrable 0 c.S)
    (fun t ht => (hb t ht.1).2)
  have hscale : d*c.S = c.timeScale := by
    unfold d Clock.S
    rw [one_div_pow]
    have hp : (64:ℝ)^(c.K-1) ≠ 0 := by positivity
    field_simp
  unfold timeMean
  change (∫ t in (0:ℝ)..c.S, f t) / c.S ≤ _
  calc
    _ ≤ (∫ t in (0:ℝ)..c.S, (3/4:ℝ)*Real.exp (-d*t)) / c.S :=
      div_le_div_of_nonneg_right hi c.S_pos.le
    _ = ((3/4:ℝ)/d) * (1-Real.exp (-d*c.S)) / c.S := by
      have hmass : (∫ t in (0:ℝ)..c.S, impulse d 0 t) = 1-Real.exp (-d*c.S) := by
        simpa only [sub_zero] using impulse_mass d 0 c.S
      rw [← hmass, ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      unfold impulse
      simp only [sub_zero]
      field_simp [hd.ne']
    _ ≤ ((3/4:ℝ)/d)*1 / c.S := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity)) c.S_pos.le
    _ = _ := by rw [mul_one, div_div, hscale]; unfold ErrorLedger.h₀; ring

end Feedback.MatrixRun
