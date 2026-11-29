import Leaf35FastLeaf
import Feedback35.Cube.ForestInterface

namespace Feedback.Cube.New35
open CubeCover (Branch Box)

def fastPass (br : Branch) (b : Box) (_ : Unit) : Bool :=
  refineCheck (fun i c => FastLeaf.check i c (-87961)) 8 br b

theorem fastPass_eq : fastPass = pass := by
  have hf : (fun i c => FastLeaf.check i c (-87961)) =
      (fun i c => checkObjectiveDAG i c (-87961)) := by
    funext i c
    exact (FastLeaf.check_eq i c _).trans (checkObjectiveDAG_eq i c _).symm
  funext br b u
  simp only [fastPass, pass, hf]

end Feedback.Cube.New35
