import Feedback35.EarlyCore
import Feedback35.EarlyTail
import Feedback35.EarlyMultipliers
import Feedback.Cube.Cover

/-! The discarded initial interval costs at most 100 times its normalized
length, even before the lower bound on the slow coordinate becomes valid. -/
noncomputable section
namespace Feedback.Cube.New35

theorem early_global_box (p : CubeCover.Point) (hp : CubeCover.InsideCube p) :
    finalObjective p.z p.u p.v ≤ 100 :=
  early_global_of_bounds hp.1 hp.2.1 hp.2.2
    (early_head_multiplier hp.1 hp.2.2) (early_tail_multiplier hp.2.2)
    (early_tail_bound hp.2.1 hp.2.2)

#print axioms early_global_box
end Feedback.Cube.New35
