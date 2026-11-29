import Feedback.Cube.CenterCheck
import Feedback35.Cube.GainCheck
import Feedback35.Cube.BranchExpr

namespace Feedback.Cube.New35
open CubeCover (Point Branch Box Trace)

/-- Recompute the objective bound for a specified box from the rational
constants, its coordinates, and the requested integer upper endpoint. -/
def checkObjective (br : Branch) (b : Box) (limit : ℤ) : Bool :=
  let env := boxVals b
  let e := BranchExpr.selectedBase br env
  match baseUpper b e with
  | none => false
  | some u => checkSaving env (BranchExpr.chooseVariance br env) u limit

theorem checkObjective_sound {br : Branch} {b : Box} {limit : ℤ}
    (passed : checkObjective br b limit = true) (p : Point) (hp : b.Contains p)
    (hu : 0 ≤ p.u) (hr : BranchExpr.branchRange br p.z) :
    finalObjective p.z p.u p.v ≤ Interval.value limit := by
  let env := boxVals b
  let e := BranchExpr.selectedBase br env
  cases hn : baseUpper b e with
  | none =>
    change (match baseUpper b e with
      | none => false
      | some n => checkSaving env (BranchExpr.chooseVariance br env) n limit) = true at passed
    simp only [hn, Bool.false_eq_true] at passed
  | some n =>
    have hρ := boxVals_sound hp
    have he := BranchExpr.base_le_selected br env (realVals p) hρ hr
    have hb := he.trans (baseUpper_sound hn p hp)
    have hv := BranchExpr.chooseVariance_upper br env (realVals p) hρ hr
    have hs : checkSaving env (BranchExpr.chooseVariance br env) n limit = true := by
      change (match baseUpper b e with
        | none => false
        | some u => checkSaving env (BranchExpr.chooseVariance br env) u limit) = true at passed
      simpa only [hn] using passed
    exact checkSaving_sound hρ hu hv hb hs

/-- A checked subdivision is sufficient even if it differs from a previously
reported numerical partition. The integer endpoint is recomputed at each leaf. -/
theorem cube_bound_of_objective_checks {α : Type} (trees : Branch → Trace α) (limit : ℤ)
    (passed : ∀ br, CubeCover.check (fun br box _ => checkObjective br box limit)
      br (CubeCover.roots br) (trees br) = true)
    (p : Point) (hp : CubeCover.InsideCube p) : finalObjective p.z p.u p.v ≤ Interval.value limit := by
  obtain ⟨br, hr⟩ := CubeCover.roots_cover hp
  have result := CubeCover.check_sound (fun br box (_ : α) => checkObjective br box limit)
    br (CubeCover.roots br) (trees br)
    (fun q => 0 ≤ q.u → BranchExpr.branchRange br q.z →
      finalObjective q.z q.u q.v ≤ Interval.value limit) (passed br)
    (fun _ _ h q hq hu hz => checkObjective_sound h q hq hu hz) p hr
  exact result (by linarith [hp.2.1.1]) (BranchExpr.range_of_root br p hr)

end Feedback.Cube.New35
