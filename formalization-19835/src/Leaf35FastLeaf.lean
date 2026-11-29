import Leaf35FastCore
import Feedback35.Cube.DAGLeaf

namespace Feedback.Cube.New35.FastLeaf

def verified : Library := cache verifiedLibrary

def check (br : CubeCover.Branch) (box : CubeCover.Box) (limit : Int) : Bool :=
  verified.check br box limit

theorem check_eq (br : CubeCover.Branch) (box : CubeCover.Box) (limit : Int) :
    check br box limit = checkObjective br box limit :=
  (check_cache verifiedLibrary br box limit).trans (checkObjectiveDAG_eq br box limit)
end Feedback.Cube.New35.FastLeaf
