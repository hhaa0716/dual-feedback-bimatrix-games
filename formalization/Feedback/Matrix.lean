import Feedback.Model
import Feedback.History
import Feedback.Rounding

/-! Map an actual finite bimatrix failure prefix to the scalar history used in
the crossover argument. The allowance for rounding is proved by projecting
the same normalized, deterministically rounded row vector on each column. -/
noncomputable section
open scoped BigOperators
namespace Feedback

def bankCenter {m : ℕ} (K : ℕ) (anchor : Fin m → ℝ)
    (branch : ℕ → ℕ → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  anchoredRows anchor (fun k : Fin K => branch k.val t)

theorem centerProjection {m : ℕ} (K : ℕ) (anchor : Fin m → ℝ)
    (branch : ℕ → ℕ → Fin m → ℝ) (t : ℕ) (a : Fin m → ℝ) :
    anchoredMean K (rowPay anchor a) (fun k => rowPay (branch k t) a) =
      rowPay (bankCenter K anchor branch t) a := by
  rw [bankCenter, rowPay_anchor, anchoredMean,
    Fin.sum_univ_eq_sum_range (f := fun k => rowPay (branch k t) a)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The specified discrete branch update, including the index tie-break. -/
def gridRow {m : ℕ} (D : ℕ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (gridCount D x (roundedGridIndices D x) i : ℝ) / D

/-- A prefix with first-LP dual certificates above the target on all pure
columns. The center, best reply and every raw dual score refer to the same two
payoff matrices. A certificate can be taken from an optimal dual solution
when its minimum score exceeds the threshold. The other gate is handled by
the separate common-weight argument. -/
structure MatrixRun (m n K T D : ℕ) (h s value : ℝ) where
  R : Fin m → Fin n → ℝ
  C : Fin m → Fin n → ℝ
  anchor : Fin m → ℝ
  branch : ℕ → ℕ → Fin m → ℝ
  firstDual : ℕ → DualWeights m
  best : ℕ → Fin n
  Runit : ∀ i j, 0 ≤ R i j ∧ R i j ≤ 1
  Cunit : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1
  anchorMix : isRowMix anchor
  branchMix : ∀ k < K, ∀ t, isRowMix (branch k t)
  security_cert : ∀ j, value ≤ rowPay anchor (fun i => R i j)
  table_best : ∀ t < T, ∀ j,
    rowPay (bankCenter K anchor branch t) (fun i => C i j) ≤
    rowPay (bankCenter K anchor branch t) (fun i => C i (best t))
  first_certificate : ∀ t < T, ∀ j,
    s < dualScore s (firstDual t) (fun i => R i j)
      (rowPay (bankCenter K anchor branch t) (fun i => R i j))
      (rowPay (bankCenter K anchor branch t) (fun i => C i (best t)) -
       rowPay (bankCenter K anchor branch t) (fun i => C i j))
  rounded : ∀ k < K, ∀ t < T,
    branch k (t+1) = gridRow D
      (mixRows (rate h k) (branch k t) (feedbackRow s (firstDual t)))

namespace MatrixRun
variable {m n K T D : ℕ} {h s value : ℝ} (z : MatrixRun m n K T D h s value)

def rawSlope (t : ℕ) : ℝ :=
  dualWeight s (z.firstDual t) / (1-dualWeight s (z.firstDual t))

theorem step_projection (hs0 : 0 < s) (hs1 : s ≤ 1/2) (hh : 0 < h)
    (hh1 : h ≤ 1) (hD : 0 < D) (k : ℕ) (hk : k < K) (t : ℕ) (ht : t < T)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    |rowPay (z.branch k (t+1)) a -
       ((1-rate h k)*rowPay (z.branch k t) a +
         rate h k*rowPay (feedbackRow s (z.firstDual t)) a)| ≤ (m:ℝ)/(2*D) := by
  have hp := And.intro (rate_pos hh k).le (rate_le_one hh hh1 k)
  have hq := feedbackRow_mix s (z.firstDual t) hs0 hs1
  have hx := z.branchMix k hk t
  have hmix := rowMix_mixture (rate h k) hp hx hq
  apply rowPay_roundStep hp (by exact_mod_cast hD) _ _ _ _
    (z.branchMix k hk (t+1)) hx hq ha
  rw [z.rounded k hk t ht]
  exact (largestRemainder_spec _ hD hmix.1 hmix.2).2.2.2

/-- The scalar failure prefix is derived from genuine payoffs; in particular,
neither the filter recurrence nor per-column separation is an input field. -/
def history (hs0 : 0 < s) (hs1 : s ≤ 1/2) (hh : 0 < h) (hh1 : h ≤ 1)
    (hD : 0 < D) : HistoryTrace (Fin n) K T h ((m:ℝ)/(2*D)) s value where
  r k t j := rowPay (z.branch k t) (fun i => z.R i j)
  c k t j := rowPay (z.branch k t) (fun i => z.C i j)
  qr t j := rowPay (feedbackRow s (z.firstDual t)) (fun i => z.R i j)
  qc t j := rowPay (feedbackRow s (z.firstDual t)) (fun i => z.C i j)
  ar j := rowPay z.anchor (fun i => z.R i j)
  ac j := rowPay z.anchor (fun i => z.C i j)
  best := z.best
  slope := z.rawSlope
  r_unit k hk t j := rowPay_bounds _ _ (z.branchMix k hk t) (fun i => z.Runit i j)
  c_unit k hk t j := rowPay_bounds _ _ (z.branchMix k hk t) (fun i => z.Cunit i j)
  qr_unit t j := rowPay_bounds _ _ (feedbackRow_mix s (z.firstDual t) hs0 hs1)
    (fun i => z.Runit i j)
  qc_unit t j := rowPay_bounds _ _ (feedbackRow_mix s (z.firstDual t) hs0 hs1)
    (fun i => z.Cunit i j)
  security := z.security_cert
  r_step k hk t ht j := z.step_projection hs0 hs1 hh hh1 hD k hk t ht _ (fun i => z.Runit i j)
  c_step k hk t ht j := z.step_projection hs0 hs1 hh hh1 hD k hk t ht _ (fun i => z.Cunit i j)
  best_col := by
    intro t ht j
    simp only [centerProjection]
    exact z.table_best t ht j
  slope_lower t _ := dual_slope_lower s (z.firstDual t) hs0 hs1
  separation := by
    intro t ht j
    simp only [centerProjection, rawSlope]
    have hsep := dual_separation s (z.firstDual t) _ _ _ hs0 hs1 (z.first_certificate t ht j)
    linarith only [hsep]

/-- The warmed-up raw first-dual slope bound on the actual, unmodified finite
payoff matrices and their largest-remainder grid update. -/
theorem warmed_raw_slope (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (hh : 0 < h) (hh' : h ≤ 1) (hD : 0 < D) (hK : 0 < K) (hdiv : 256 ∣ K)
    (hβ : 1/(7*(K:ℝ))+(T:ℝ)*((m:ℝ)/(2*D)) ≤ 1/65536)
    (t : ℕ) (ht : t<T) (hwarm : window h (3*K/16 - 1) ≤ t) :
    z.rawSlope t < 1/s-5/4-3/20 :=
  (z.history (by linarith) (by linarith) hh hh' hD).history_cap hs hs' hv hh hh'
    (by positivity) hK hdiv hβ t ht hwarm

end MatrixRun
end Feedback
