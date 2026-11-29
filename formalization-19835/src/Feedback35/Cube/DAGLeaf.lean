import Feedback35.Cube.DAGLeafCore
import Feedback35.Cube.DAGPrograms

namespace Feedback.Cube.New35

open CubeCover (Branch Box Point)

def verifiedLibrary : DAG.Library where
  A := DAG.Programs.A
  B := DAG.Programs.B
  cap := DAG.Programs.cap
  fallback := DAG.Programs.fallback
  base := DAG.Programs.base
  gain := DAG.Programs.gain

def checkObjectiveDAG (br : Branch) (b : Box) (limit : ℤ) : Bool :=
  verifiedLibrary.check br b limit

theorem checkObjectiveDAG_eq (br : Branch) (b : Box) (limit : ℤ) :
    checkObjectiveDAG br b limit = checkObjective br b limit :=
  DAG.Library.check_eq verifiedLibrary br b limit

theorem checkObjectiveDAG_sound {br : Branch} {b : Box} {limit : ℤ}
    (passed : checkObjectiveDAG br b limit = true) (p : Point) (hp : b.Contains p)
    (hu : 0 ≤ p.u) (hr : BranchExpr.branchRange br p.z) :
    finalObjective p.z p.u p.v ≤ Interval.value limit := by
  rw [checkObjectiveDAG_eq] at passed
  exact checkObjective_sound passed p hp hu hr

end Feedback.Cube.New35
