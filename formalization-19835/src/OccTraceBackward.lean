import OccTraceLocal

/-! Extend the failed run backwards by its initial branch state.  For a fixed
observation round `t`, the arguments of all these signals are *total elapsed
lags*. A failed-round inequality is available exactly for `d ≤ t`. -/

noncomputable section
namespace Feedback.OccTrace

variable {m n K T D : ℕ} {h s value : ℝ}
variable (z : MatrixRun m n K T D h s value)

def invalid (t d : ℕ) : ℝ := if d ≤ t then 0 else 1

def pastQ (init : Fin m → ℝ) (t d : ℕ) : Fin m → ℝ :=
  if d ≤ t then q z (t-d) else init

def pastX (t d : ℕ) : Fin m → ℝ := x z (t-d)

def pastBest (t d : ℕ) : Fin n := z.best (t-d)

def pastEta (t d : ℕ) : ℝ := eta z (t-d)

def pastDelta (t d : ℕ) : ℝ :=
  if d ≤ t then z.rawSlope (t-d) - ell s else 0

def pastB (t d : ℕ) : ℝ :=
  if d ≤ t then excess (z.rawSlope (t-d)) else 0

theorem invalid_range (t d : ℕ) : 0 ≤ invalid t d ∧ invalid t d ≤ 1 := by
  by_cases hv : d ≤ t <;> simp [invalid, hv]

theorem pastQ_mix (init : Fin m → ℝ) (hinit : isRowMix init)
    (hs : 0 < s) (hs' : s ≤ 1/2) (t d : ℕ) : isRowMix (pastQ z init t d) := by
  unfold pastQ
  split
  · exact q_mix z hs hs' _
  · exact hinit

theorem pastX_mix (hK : 0 < K) (t d : ℕ) : isRowMix (pastX z t d) :=
  x_mix z hK _

theorem pastEta_range (hK : 0 < K) (t d : ℕ) :
    0 ≤ pastEta z t d ∧ pastEta z t d ≤ 1 := eta_range z hK _

theorem pastB_nonneg (t d : ℕ) : 0 ≤ pastB z t d := by
  unfold pastB
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem pastDelta_nonneg (hs : 0 < s) (hs' : s ≤ 1/2) (t d : ℕ) :
    0 ≤ pastDelta z t d := by
  unfold pastDelta
  split
  · exact sub_nonneg.mpr (raw_ge_ell z hs hs' _)
  · exact le_rfl

theorem pastDelta_upper (hbase : ell s ≤ 1/4) (t d : ℕ) :
    pastDelta z t d ≤ 1/4-ell s+pastB z t d := by
  by_cases hv : d ≤ t
  · simp only [pastDelta, pastB, if_pos hv]
    have hb : z.rawSlope (t-d)-1/4 ≤ excess (z.rawSlope (t-d)) := le_max_right _ _
    linarith
  · simp only [pastDelta, pastB, if_neg hv, add_zero]
    linarith

/-- A uniform raw-dual bound suffices here even at cold and prehistory times. -/
theorem slope_le_twentyone_fifths (hs : 99/500 ≤ s) (hs' : s ≤ 1/2) (u : ℕ) :
    z.rawSlope u ≤ 21/5 := by
  have hw := (dualWeight_bounds s (z.firstDual u) hs').2
  apply (div_le_iff₀ (show 0 < 1-dualWeight s (z.firstDual u) by linarith)).mpr
  linarith

theorem pastB_le_four (hs : 99/500 ≤ s) (hs' : s ≤ 1/2) (t d : ℕ) :
    pastB z t d ≤ 4 := by
  by_cases hv : d ≤ t
  · simp only [pastB, if_pos hv, excess, max_le_iff]
    constructor
    · norm_num
    · linarith [slope_le_twentyone_fifths z hs hs' (t-d)]
  · simp [pastB,hv]

theorem pastDelta_le_four (hs : 99/500 ≤ s) (hs' : s ≤ 1/2) (t d : ℕ) :
    pastDelta z t d ≤ 4 := by
  by_cases hv : d ≤ t
  · simp only [pastDelta,if_pos hv]
    have hl : 1/5 ≤ ell s := (le_div_iff₀ (by linarith : 0 < 1-s)).mpr (by linarith)
    linarith [slope_le_twentyone_fifths z hs hs' (t-d)]
  · simp [pastDelta,hv]

theorem ell_le_one (hs' : s ≤ 1/2) : ell s ≤ 1 := by
  apply (div_le_iff₀ (show 0 < 1-s by linarith)).mpr
  linarith

/-- Backward pointwise first-gate lower bound. Only prehistory is charged. -/
theorem past_row_lower (init : Fin m → ℝ) (hinit : isRowMix init)
    (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2)
    (t : ℕ) (ht : t < T) (d : ℕ) (j : Fin n) :
    colPay z.R (pastX z t d) j + ell s - (1-colPay z.C (pastX z t d) j)/4 -
      pastB z t d ≤ colPay z.R (pastQ z init t d) j + 2*invalid t d := by
  by_cases hv : d ≤ t
  · simpa [pastX,pastQ,pastB,invalid,hv] using
      actual_row_lower z hK hs hs' (t-d) (by omega) j
  · simp only [pastX,pastQ,pastB,invalid,if_neg hv,sub_zero,mul_one]
    have hr : colPay z.R (x z (t-d)) j ≤ 1 :=
      (rowPay_bounds _ _ (x_mix z hK _) (fun i => z.Runit i j)).2
    have hc : colPay z.C (x z (t-d)) j ≤ 1 :=
      (rowPay_bounds _ _ (x_mix z hK _) (fun i => z.Cunit i j)).2
    have hi : 0 ≤ colPay z.R init j :=
      (rowPay_bounds _ _ hinit (fun i => z.Runit i j)).1
    linarith only [ell_le_one hs',hr,hc,hi]

/-- Backward energy inequality before using the security deficit. -/
theorem past_energy (init : Fin m → ℝ) (hinit : isRowMix init)
    (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2)
    (y : Fin n → ℝ) (hy : isRowMix y) (t : ℕ) (ht : t < T) (d : ℕ) :
    ell s * pastEta z t d ≤ (1-s)*pastDelta z t d +
      rowPay y (colPay z.R (pastQ z init t d)) - rowPay y (colPay z.R (pastX z t d)) +
      2*invalid t d := by
  by_cases hv : d ≤ t
  · simpa [pastEta,pastDelta,pastX,pastQ,invalid,hv] using
      actual_energy z hK hs hs' y hy (t-d) (by omega)
  · simp only [pastDelta,pastQ,invalid,if_neg hv,mul_zero,zero_add,mul_one]
    have hi := (rowPay_bounds y (colPay z.R init) hy
      (fun j => rowPay_bounds _ _ hinit (fun i => z.Runit i j))).1
    have hx := (rowPay_bounds y (colPay z.R (pastX z t d)) hy
      (fun j => rowPay_bounds _ _ (pastX_mix z hK t d) (fun i => z.Runit i j))).2
    have he := pastEta_range z hK t d
    have hprod := mul_le_mul_of_nonneg_right (ell_le_one hs') he.1
    linarith only [hi,hx,hprod,he.2]

theorem past_energy_deficit (init : Fin m → ℝ) (hinit : isRowMix init)
    (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2)
    (y : Fin n → ℝ) (hy : isRowMix y) (t : ℕ) (ht : t < T) (d : ℕ) :
    ell s * pastEta z t d ≤ (1-s)*pastDelta z t d +
      rowPay (pastX z t d) (deficitColumn z y) -
      rowPay (pastQ z init t d) (deficitColumn z y) + 2*invalid t d := by
  rw [deficitColumn_pay z y _ (pastX_mix z hK t d),
    deficitColumn_pay z y _ (pastQ_mix z init hinit hs hs' t d)]
  linarith [past_energy z init hinit hK hs hs' y hy t ht d]

end Feedback.OccTrace
