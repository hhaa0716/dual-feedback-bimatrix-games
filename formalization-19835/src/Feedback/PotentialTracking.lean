import Feedback.PotentialLipschitzTracking
import Feedback.PotentialFunctions

/-! Time averages for the two concrete potentials. The jointly Lipschitz
head estimate allows the correction to depend on both coordinates at once. -/
open Set MeasureTheory
open scoped Interval
noncomputable section
namespace Feedback.MatrixRun
open PotentialFunctions

variable {m n : ℕ} {s value : ℝ} (c : Clock)
    (z : MatrixRun m n c.K c.T (c.D m) c.h s value)

theorem paper_head_potential_scale (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K)
    (hk : k.val < 2*c.K/3) :
    |timeMean c.S (fun t => P (paperBranch c z (paperBuffer c) t) (paperBufferedTail c z t) *
      (paperBranch c z k.val t - paperBranch c z (paperBuffer c) t))| ≤
        16*0.560487025*ErrorLedger.h₀ c + 48*0.1430163*ErrorLedger.h₁ :=
  paper_head_lipschitz_scale c z hs hs' k hk (H := P)
    (by norm_num) (by norm_num) (fun _ hz _ hv => P_abs hz hv)
      (fun x _ y _ v _ w _ => P_lip x y v w)

theorem paper_tail_potential_scale (hs : 99/500 ≤ s) (hs' : s ≤ 1/5) (k : Fin c.K)
    (hk : paperBuffer c + 20 ≤ k.val) :
    |timeMean c.S (fun t => Q c (paperBranch c z k.val t) *
      (paperBranch c z (paperBuffer c) t - paperBranch c z k.val t))| ≤
        12*ErrorLedger.MQ c*ErrorLedger.h₀ c + 16*0.0162354*ErrorLedger.h₁ :=
  paper_tail_lipschitz_scale c z hs hs' k hk (φ := Q c)
    (by cases c <;> norm_num [ErrorLedger.MQ]) (by norm_num)
    (fun _ hx => Q_abs c hx) (fun x _ y _ => Q_lip c x y)

end Feedback.MatrixRun
