import Feedback.Cube.DAGLeaf
import NativeForest.Shape

/-! Optional compiler-trusting check of the published split geometry. Leaf
labels are unit. Each leaf obtains its interval bound by re-evaluating the
DAG proven equivalent to the sound objective checker. -/
namespace Feedback.Cube.NativeForest
open CubeCover (Axis Branch Box Point Trace)

def pass (br : Branch) (b : Box) (_ : Unit) : Bool := checkObjectiveDAG br b (-1099512)

structure Piece (br : Branch) (b : Box) where
  tree : Trace Unit
  ok : CubeCover.check pass br b tree = true

def Piece.merge {br : Branch} {b : Box} (a : Axis)
    (l : Piece br (b.left a)) (r : Piece br (b.right a)) : Piece br b where
  tree := .split a l.tree r.tree
  ok := by simp only [CubeCover.check, l.ok, r.ok, Bool.true_and]

theorem whole (pieces : (br : Branch) → Piece br (CubeCover.roots br))
    (p : Point) (hp : CubeCover.InsideCube p) : finalObjective p.z p.u p.v ≤ -1/1000000 := by
  have heq : pass = fun br box (_ : Unit) => checkObjective br box (-1099512) := by
    funext br b a
    exact checkObjectiveDAG_eq br b (-1099512)
  have hpass (br : Branch) :
      CubeCover.check (fun index b (_ : Unit) => checkObjective index b (-1099512))
        br (CubeCover.roots br) (pieces br).tree = true := by
    rw [← heq]
    exact (pieces br).ok
  exact (cube_bound_of_objective_checks (fun br => (pieces br).tree) (-1099512) hpass p hp).trans
    (by norm_num [Interval.value, Interval.scale])
end Feedback.Cube.NativeForest





