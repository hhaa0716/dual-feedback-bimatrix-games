import Feedback.Cube.Objective
import Feedback35.Cube.Objective

/-! The certified restricted-domain function agrees with the physical
upper envelope used by the time-mean argument, at every real triple. -/
namespace Feedback.ObjectiveAgreement35

theorem finalObjective_eq (z u v : ℝ) :
    Cube.New35.finalObjective z u v = Cube.finalObjective z u v := rfl

#print axioms finalObjective_eq
end Feedback.ObjectiveAgreement35
