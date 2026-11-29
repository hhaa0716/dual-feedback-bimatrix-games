import Feedback35.Cube.Forest.Root0
import Feedback35.Cube.Forest.Root1
import Feedback35.Cube.Forest.Root2
import Feedback35.Cube.Forest.Root3
import Feedback35.Cube.Forest.Root4

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def verified : (br : CubeCover.Branch) → Piece br (root br)
  | .b0 => root0
  | .b1 => root1
  | .b2 => root2
  | .b3 => root3
  | .b4 => root4

theorem full_cube (p : CubeCover.Point) (hp : InsideDomain p) :
    finalObjective p.z p.u p.v ≤ -(8/100000000) := whole verified p hp

end Feedback.Cube.New35.Forest

#print axioms Feedback.Cube.New35.Forest.full_cube
