import OccFilterExpect
import OccFilterTracking

noncomputable section
open scoped BigOperators
namespace Feedback.OccFilter

variable {m n : ℕ} {value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h accuracy value)

theorem branch_ge_clipped (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 c.S) :
    1/4 + geomSum (rate c.h k) (fun j => gridSlope c z j - 1/4)
      (MatrixRun.physicalIndex c t) -
      1/50000000 ≤ MatrixRun.paperBranch c z k t := by
  let i := MatrixRun.physicalIndex c t
  have hθ := MatrixRun.cellFraction_mem c ht
  have hh := c.h_pos
  have hμ := MatrixRun.heldSlope_mean_range c z
    (by norm_num [accuracy]) (by norm_num [accuracy])
  have hp := rate_pos hh k
  have hp' := rate_le_one hh c.h_le_one k
  have htr := filter_ge_geom (paperRate k)
    (timeMean c.S (MatrixRun.heldSlope c z)) hh (gridSlope c z)
    (gridSlope_mem c z) hμ.1 hp.le hp' i hθ.1 hθ.2
  have hscale := rate_le_small c k
  have htime := MatrixRun.physical_time_eq c t
  change _ ≤ filterConvolution _ _ _ ((((MatrixRun.physicalIndex c t:ℕ):ℝ) +
    MatrixRun.cellFraction c t)*c.h) at htr
  rw [htime, filterConvolution_eq_expFilter] at htr
  change 1/4 + geomSum (rate c.h k) (fun j => gridSlope c z j - 1/4) i -
    (15/2)*rate c.h k ≤ MatrixRun.paperBranch c z k t at htr
  change 1/4 + geomSum (rate c.h k) (fun j => gridSlope c z j - 1/4) i -
      1/50000000 ≤ MatrixRun.paperBranch c z k t
  linarith only [htr,hscale]

theorem branch_ge_excess (hm : 0 < m) (hv : accuracy < value)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 c.S) :
    1/4 + 191/200*geomExcess (rate c.h k) (MatrixRun.physicalIndex c t) z.rawSlope -
      1/50000000 ≤ MatrixRun.paperBranch c z k t := by
  have hr := geom_retained c z hm hv (MatrixRun.physicalIndex_lt c t).le
    ⟨(rate_pos c.h_pos k).le,rate_le_one c.h_pos c.h_le_one k⟩
  change 191/200 * geomExcess (rate c.h k) _ z.rawSlope ≤
    geomSum (rate c.h k) (fun j => gridSlope c z j - 1/4) _ at hr
  linarith only [hr,branch_ge_clipped c z k ht]

theorem tail_ge_excess (hm : 0 < m) (hv : accuracy < value)
    {t : ℝ} (ht : t ∈ Set.Icc 0 c.S) :
    1/4 + 191/200 * outerExcess c z (MatrixRun.physicalIndex c t) - 1/50000000 ≤
      MatrixRun.paperFullTail c z t := by
  have bound := transport c z t (MatrixRun.physicalIndex c t) (191/200) (1/4-1/50000000)
    (fun k _ => by linarith only [branch_ge_excess c z hm hv k.val ht])
  linarith only [bound]

theorem floor_of_excess (hm : 0 < m) (hv : accuracy < value)
    {t : ℝ} (ht : t ∈ Set.Icc 0 c.S)
    (hB : 164/10000 ≤ outerExcess c z (MatrixRun.physicalIndex c t)) :
    17/64 < MatrixRun.paperFullTail c z t := by
  linarith only [tail_ge_excess c z hm hv ht, hB]

end Feedback.OccFilter
