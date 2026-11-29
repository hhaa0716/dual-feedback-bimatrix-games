import OccDiscreteModel
import OccRunRec
import OccTraceClockBounds
import OccTraceTracking

/-! The slow-tail occupancy cut for the actual all-failure trajectory.
The only additional game data are the minimizing security opponent and
the common initial branch row, both supplied by the algorithm initializer. -/
noncomputable section
namespace Feedback.OccActual35
open OccTrace OccKernel Occupancy35 MatrixRun

theorem discrete_excess : DiscreteExcess := by
  intro m n _ _ value run second high failed opp common t ht hafter
  obtain ⟨y,hy,hmin⟩ := opp
  let c := Clock.long
  let init := run.branch 0 0
  have hinit : isRowMix init := run.branchMix 0 c.K_pos 0
  have hs : 0 < target := by norm_num [target]
  have hs' : target ≤ 1/5 := by norm_num [target]
  have half : target ≤ 1/2 := by norm_num [target]
  have hpure (u : ℕ) (hu : u < c.T) (j : Fin n) :
      colPay run.R (q run u) j + colPay run.C (q run u) j ≤ 2-ell target :=
    (Update35Game.reference_payoff_sum c run hs half second failed u hu j).le
  have htrack := center_tracking_actual c run (Fin.pos_iff_nonempty.mpr inferInstance)
    hs half t ht common
  obtain ⟨hD,hE,hQ,h1⟩ := clock_side_bounds c run hs hs' y hy hmin t ht hafter hpure htrack
  apply excess_gt_of_ancestry (stageQ c run init t) hD hE hQ h1
  exact fun hcap k hk1 hk32 => clock_recurrence c run init hinit high t ht hafter htrack hcap k hk1 hk32

#print axioms discrete_excess
end Feedback.OccActual35
