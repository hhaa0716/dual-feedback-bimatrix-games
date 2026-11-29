import Feedback35.Cube.SoundAssembly
import Feedback35.Cube.DAGLeaf

/-! Assembly interface. The terminal limit is the floor of −8·10⁻⁸·2⁴⁰.
The tree records only split directions; `pass` recomputes the whole leaf bound. -/
namespace Feedback.Cube.New35
open CubeCover (Point Branch Box Trace Axis)

def pass (br : Branch) (b : Box) (_ : Unit) : Bool :=
  refineCheck (fun i c => checkObjectiveDAG i c (-87961)) 8 br b

structure Piece (br : Branch) (b : Box) where
  tree : Trace Unit
  ok : CubeCover.check pass br b tree = true

def Piece.merge {br : Branch} {b : Box} (a : Axis)
    (l : Piece br (b.left a)) (r : Piece br (b.right a)) : Piece br b where
  tree := .split a l.tree r.tree
  ok := Bool.and_eq_true_iff.mpr ⟨l.ok, r.ok⟩

theorem whole (pieces : (br : Branch) → Piece br (root br))
    (p : Point) (hp : InsideDomain p) : finalObjective p.z p.u p.v ≤ -(8/100000000) := by
  have heq : (fun i c => checkObjectiveDAG i c (-87961)) = (fun i c => checkObjective i c (-87961)) := by
    funext i c
    exact checkObjectiveDAG_eq i c (-87961)
  let lift (f : Branch → Box → Bool) : Branch → Box → Unit → Bool :=
    fun br b _ => refineCheck f 8 br b
  have ha : pass = lift (fun i c => checkObjective i c (-87961)) := congrArg lift heq
  have ok (br : Branch) : CubeCover.check (lift (fun i c => checkObjective i c (-87961)))
      br (root br) (pieces br).tree = true := by
    rw [← ha]
    exact (pieces br).ok
  exact (checked_refined_bound (fun br => (pieces br).tree) (-87961) 8 ok p hp).trans
    (by norm_num [Interval.value, Interval.scale])

end Feedback.Cube.New35
