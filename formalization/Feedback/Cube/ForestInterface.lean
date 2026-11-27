import Feedback.Cube.LeafCheck

namespace Feedback.CubeCover.Computed

def accepted (br : Branch) (b : Box) (_ : ℤ) : Bool :=
  Cube.checkObjective br b (-1099512)

structure Piece (br : Branch) (b : Box) where
  tree : Trace ℤ
  correct : check accepted br b tree = true

def Piece.merge {br : Branch} {b : Box} (axis : Axis)
    (l : Piece br (b.left axis)) (r : Piece br (b.right axis)) : Piece br b where
  tree := .split axis l.tree r.tree
  correct := Bool.and_eq_true_iff.mpr ⟨l.correct,r.correct⟩

theorem all_checked (forest : (br : Branch) → Piece br (roots br)) (p : Point) (hp : InsideCube p) :
    Cube.finalObjective p.z p.u p.v ≤ -(1/1000000) := by
  apply le_trans (Cube.cube_bound_of_objective_checks (fun br => (forest br).tree) (-1099512)
    (fun br => (forest br).correct) p hp)
  norm_num [Cube.Interval.value, Cube.Interval.scale]

end Feedback.CubeCover.Computed
