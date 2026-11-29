import Feedback.Bidirectional
import Feedback.PeriodicFilter
import Feedback.PaperMomentFilter

/-! Physical forward and backward filters of the actual finite run. -/
noncomputable section
open MeasureTheory Set
open scoped Interval BigOperators
namespace Feedback.Bidirectional

theorem backward_continuous {a : ℝ → ℝ} (α S : ℝ)
    (hi : ∀ x y, IntervalIntegrable a volume x y) : Continuous (backward α S a) := by
  let w (u : ℝ) := (α * Real.exp (-α*u))*a u
  have iw (x y : ℝ) : IntervalIntegrable w volume x y :=
    (hi x y).continuousOn_mul (by fun_prop)
  have hc := (intervalIntegral.continuous_primitive iw S).neg
  have he : backward α S a = fun t => Real.exp (α*t) * (-(∫ u in S..t, w u)) := by
    funext t
    unfold backward
    rw [← intervalIntegral.integral_symm, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [w,impulse]
    rw [show -α*(u-t)=α*t+-α*u by ring, Real.exp_add]
    ring
  rw [he]
  exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (α*t))).mul hc

/-- Tracking for arbitrary bounded locally integrable slope signals. -/
theorem physical_tracking {a : ℝ → ℝ} {S μ : ℝ} (hS : 0 < S) (K : ℕ) (hK : 3 ≤ K)
    (hμ : μ ∈ Icc 0 4) (ha : ∀ t, a t ∈ Icc 0 4) (hi : ∀ l r, IntervalIntegrable a volume l r) :
    (∑ k ∈ Finset.range K, (∫ t in (0:ℝ)..S, |backward ((1/64:ℝ)^k) S a t -
      expFilter ((1/64:ℝ)^k) μ a t|)) / (K * S) ≤
      9 / Real.sqrt K + 4 * (64:ℝ)^(K-1) / S := by
  choose A B hA hB dA dB eA eB rA edge using
    fun k : ℕ => periodicFilter_pair (by positivity : (0:ℝ)<(1/64:ℝ)^k) hS hμ ha hi
  exact sum_tracking hS K hK A B hA hB dA dB eA eB (rA 0) edge

end Feedback.Bidirectional

namespace Feedback.MatrixRun

/-- Lemma 3.2(2) on either specified clock, driven by the clipped slope of
the first LP, with every branch initialized at the full time mean. -/
theorem paper_backward_tracking {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value) (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) :
    (∑ k : Fin c.K, timeMean c.S (fun t => |Bidirectional.backward (paperRate k.val) c.S
      (heldSlope c z) t - paperBranch c z k.val t|)) / c.K ≤
      22 * ErrorLedger.rootTerm c + 4 * ErrorLedger.h₀ c := by
  have hK : 3 ≤ c.K := by have := c.K_large; omega
  have hm := heldSlope_mean_range c z hs hs'
  have h := Bidirectional.physical_tracking c.S_pos c.K hK (μ := timeMean c.S (heldSlope c z))
    ⟨le_trans (by norm_num) hm.1, hm.2⟩ (heldSlope_range c z hs hs')
    (heldSlope_intervalIntegrable c z hs hs')
  let F (k : ℕ) := ∫ t in (0:ℝ)..c.S, |Bidirectional.backward (paperRate k) c.S (heldSlope c z) t -
    paperBranch c z k t|
  have eq : (∑ k : Fin c.K, F k.val / c.S) / c.K =
      (∑ k ∈ Finset.range c.K, F k) / (c.K * c.S) := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (f := F), div_div, mul_comm c.S]
  change (∑ k : Fin c.K, F k.val / c.S) / c.K ≤ _
  rw [eq]
  apply h.trans
  have k1 : 1 ≤ (c.K:ℝ) := by exact_mod_cast (show 1 ≤ c.K by omega)
  have ks : 0 < (c.K:ℝ) := by linarith
  have r0 : 1 / Real.sqrt (c.K:ℝ) ≤ ErrorLedger.rootTerm c := by
    unfold ErrorLedger.rootTerm
    calc
      _ = Real.sqrt (1/(c.K:ℝ)) := by rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
      _ ≤ _ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith [Real.log_nonneg k1]) ks.le)
  have eqh : 4 * (64:ℝ)^(c.K-1) / c.S = 4 * ErrorLedger.h₀ c := by
    unfold Clock.S ErrorLedger.h₀
    have cs := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2^30) c.scale_lower
    field_simp
  rw [eqh]
  have rN : 0 ≤ ErrorLedger.rootTerm c := Real.sqrt_nonneg _
  apply add_le_add _ le_rfl
  calc
    9 / Real.sqrt (c.K:ℝ) = 9 * (1 / Real.sqrt (c.K:ℝ)) := by ring
    _ ≤ 9 * ErrorLedger.rootTerm c := mul_le_mul_of_nonneg_left r0 (by norm_num)
    _ ≤ _ := by linarith

end Feedback.MatrixRun



