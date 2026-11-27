import Feedback.Matrix
import Feedback.History
import Feedback.Clocks
import Feedback.Clip

/-! The paper's two clocks and the discrete matrix trajectory use the same
indices in both results. A prefix may end before the prescribed horizon. -/
noncomputable section
namespace Feedback
namespace MatrixRun

variable {m n L : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K L (c.D m) c.h s value)

/-- Any qualifying first-LP certificate on the current round has its raw
slope strictly below the reduced cap once the historical window fits. -/
theorem paper_history_cap (hm : 0 < m) (hL : L ≤ c.T)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (t : ℕ) (ht : t < L) (hp : window c.h (c.H-1) ≤ t) :
    z.rawSlope t < reducedCap s := by
  let tr := z.history (by linarith) (by linarith) c.h_pos c.h_le_one (c.D_pos hm)
  have hL' : (L : ℝ) ≤ (c.T : ℝ) := by exact_mod_cast hL
  have hb : 1/(7*(c.K:ℝ))+(L:ℝ)*c.eps m ≤ 1/65536 := by
    calc
      _ ≤ c.beta m := add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_right hL' (c.eps_nonneg hm))
      _ ≤ _ := c.beta_bound hm
  exact tr.history_cap hs hs' hv c.h_pos c.h_le_one (c.eps_nonneg hm) c.K_pos
    c.K_dvd256 hb t ht hp

/-- The full column inequality, including initial rounds. The interpolation
error is an explicit input; taking it to be zero gives the discrete version. -/
theorem paper_column_separation (hm : 0 < m) (hL : L ≤ c.T)
    (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (hv : s < value)
    (t : ℕ) (ht : t < L) (j : Fin n) (interp : ℝ) (hi : interp ≤ c.mu) :
    let row := fun j => rowPay (bankCenter c.K z.anchor z.branch t) (fun i => z.R i j)
    let col := fun j => rowPay (bankCenter c.K z.anchor z.branch t) (fun i => z.C i j)
    let q := rowPay (feedbackRow s (z.firstDual t)) (fun i => z.R i j)
    let a := clipSlope s (z.rawSlope t)
    let anchor := rowPay z.anchor (fun i => z.R i j)
    1/5 * (1+a) - (clipA s + clipB s*a)
        - payoffScale s * clipPenalty s (decide (t < window c.h (c.H-1))) - c.mu
      ≤ payoffScale s * (q - row j + a*(col (z.best t)-col j))
        - (max (1/5) (payoffScale s*anchor) - payoffScale s*anchor)/4 - interp := by
  let tr := z.history (by linarith) (by linarith) c.h_pos c.h_le_one (c.D_pos hm)
  have hrow (j : Fin n) : tr.rowValue t j =
      rowPay (bankCenter c.K z.anchor z.branch t) (fun i => z.R i j) :=
    centerProjection _ _ _ _ _
  have hcol (j : Fin n) : tr.colValue t j =
      rowPay (bankCenter c.K z.anchor z.branch t) (fun i => z.C i j) :=
    centerProjection _ _ _ _ _
  have hcen : isRowMix (bankCenter c.K z.anchor z.branch t) :=
    rowMix_anchor c.K_pos z.anchorMix (fun k => z.branchMix k.val k.isLt t)
  have hcu (j : Fin n) := rowPay_bounds _ _ hcen (fun i => z.Cunit i j)
  have hsep := tr.separation t ht j
  change tr.rowValue t j + s + z.rawSlope t *
    (s - (tr.colValue t (z.best t) - tr.colValue t j)) <
    rowPay (feedbackRow s (z.firstDual t)) (fun i => z.R i j) at hsep
  rw [hrow, hcol, hcol] at hsep
  dsimp only
  apply scaled_clipped_separation _ hs hs' (tr.slope_lower t ht)
    (tr.raw_slope_bound (by linarith) hv t ht)
  · intro hw
    have hpost : window c.h (c.H-1) ≤ t := by
      by_contra! hw'
      simp [hw'] at hw
    exact (paper_history_cap c z hm hL hs hs' hv t ht hpost).le
  · exact sub_nonneg.mpr (z.table_best t ht j)
  · linarith only [(hcu (z.best t)).2, (hcu j).1]
  · change _ + _ + tr.slope t * _ < _ at hsep
    linarith only [hsep]
  · exact hv.le.trans (z.security_cert j)
  · exact hi

end MatrixRun
end Feedback
