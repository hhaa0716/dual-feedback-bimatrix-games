import OccTraceEnergy
import OccTraceBackward

/-! Minimax energy on the actual rounded lag trajectory. The only analytic
inputs are center tracking, a one-step lag-kernel comparison, and a bound
on the probability of reaching the initialized prehistory. -/
noncomputable section
namespace Feedback.OccTrace
open OccKernel OccFrozen
open scoped BigOperators

variable {m n K T D : ℕ} {h s value : ℝ}
variable (z : MatrixRun m n K T D h s value)

theorem bounded_padded (u : ℕ → ℝ) (t : ℕ) :
    Bounded (fun d => if d ≤ t then u (t-d) else 0) := by
  let total := ∑ v ∈ Finset.range (t+1), |u v|
  have htotal : 0 ≤ total := Finset.sum_nonneg fun v _ => abs_nonneg _
  refine ⟨total,fun d => ?_⟩
  change |if d ≤ t then u (t-d) else 0| ≤ total
  split_ifs with hd
  · exact Finset.single_le_sum (fun i _ => abs_nonneg (u i))
      (Finset.mem_range.mpr (show t-d < t+1 by omega))
  · simpa only [abs_zero] using htotal

theorem mean_pastDelta_le (M : LagKernel) (hM : IsAverage M) (t : ℕ)
    (hbase : ell s ≤ 1/4) (i : ℕ) :
    M (pastDelta z t) i ≤ 1/4-ell s+M (pastB z t) i :=
  mean_delta_le M hM (pastDelta z t) (pastB z t) (ell s)
    (bounded_padded (fun v => z.rawSlope v-ell s) t)
    (bounded_padded (fun v => excess (z.rawSlope v)) t)
    (pastDelta_upper z hbase t) i

theorem mean_past_energy (init : Fin m → ℝ) (hinit : isRowMix init)
    (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1/2)
    (y : Fin n → ℝ) (hy : isRowMix y) (hmin : ∀ i, rowPay y (z.R i) ≤ value)
    (t : ℕ) (ht : t < T) (M W : LagKernel) (hM : IsAverage M) (hW : IsAverage W)
    (ν ζ : ℝ)
    (htrack : ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ 1) → ∀ d,
      |rowPay (pastX z t d) a - (rowPay z.anchor a/4 +
        (3/4)*W (fun n => rowPay (pastQ z init t n) a) d)| ≤ ν)
    (hdom : ∀ f, UnitSignal f → M (W f) 0 ≤ (1+1/6)*M f 0 + ζ) :
    ell s*M (pastEta z t) 0 ≤ (1-s)*M (pastDelta z t) 0 + ν +
      (3/4)*ζ + 2*M (invalid t) 0 := by
  let a := deficitColumn z y
  let d : Signal := fun i => rowPay (pastQ z init t i) a
  have ha (i : Fin m) : 0 ≤ a i ∧ a i ≤ 1 :=
    deficitColumn_range z y hy hmin (security_value_le_one z) i
  have hdu : UnitSignal d := fun i =>
    rowPay_bounds _ _ (pastQ_mix z init hinit hs hs' t i) ha
  apply mean_energy M W hM hW (pastEta z t) (pastDelta z t) d (invalid t) s (ell s) ν
    (b_unit (pastEta_range z hK t))
    (bounded_padded (fun v => z.rawSlope v-ell s) t) hdu (invalid_range t) _ 0 ((3/4)*ζ)
    (one_step_drift hM d hdu 0 ζ (hdom d hdu))
  intro i
  have henergy := past_energy_deficit z init hinit hK hs hs' y hy t ht i
  have hcenter := (abs_le.mp (htrack a ha i)).2
  have hzero : rowPay z.anchor a = 0 := deficitColumn_anchor z y hy hmin
  rw [hzero,zero_div,zero_add] at hcenter
  change rowPay (pastX z t i) a - (3/4)*W d i ≤ ν at hcenter
  change ell s * pastEta z t i ≤ (1-s)*pastDelta z t i +
    rowPay (pastX z t i) a - d i + 2 *invalid t i at henergy
  linarith only [henergy,hcenter]

end Feedback.OccTrace
