import Feedback.HeadBudget
import Feedback.HeadEnvelope
import Feedback.Cube.Objective

/-! Assemble the estimates of the reference head, savings and tail for one
active bin. The square-completion credit in the first two bounds cancels. -/
noncomputable section
namespace Feedback.PointwiseAlgebra

theorem combine {z u v head saving tail : ℝ} {i : Fin 6}
    (hu : 0 ≤ u) (hi : Cube.binStart i.val ≤ Cube.varianceCap u) :
    let f := Cube.gate z
    let B := ErrorLedger.B .long
    let E := Cube.headVariance z u v / (1-5*B)
    let credit := HeadEnvelope.binDeduction (3*f/4*(1/5-B)) (Cube.binStart i.val) E
    head ≤ (f*u-v)/8 +
      (3*(v+f*u)^2+(max (v+f*u-2*f) 0)^2-4*(max (v-f*u) 0)^2)/(64*f) +
      Cube.trapezoid24 ((v+f*u-2*f)/2) ((v-f*u)/2) - (1/5-B)*f*u^2/2 + E-credit →
    Cube.binGain z u v i-credit ≤ saving →
    tail ≤ -(1/5-B)*v^2/2 - Cube.tailMultiplier v*(z-v) + Cube.tailBound u v →
    head-saving+tail-Cube.headMultiplier z v*(u-z)+ErrorLedger.A .long*(f*u+v)/2 ≤
      Cube.finalObjective z u v := by
  intro f B E credit hhead hsaving htail
  have hbin := Cube.binnedGain_le (z := z) (v := v) hi
  rw [Cube.finalObjective_eq_binned hu]
  unfold Cube.baseValue Cube.baseWithVariance Cube.headAndTail
  dsimp only
  change head-saving+tail-Cube.headMultiplier z v*(u-z)+ErrorLedger.A .long*(f*u+v)/2 ≤
    f*u/8-v/8 +
      (3*(v+f*u)^2+Cube.posPart (v+f*u-2*f)^2-4*Cube.posPart (v-f*u)^2)/(64*f) +
      Cube.trapezoid24 ((v+f*u-2*f)/2) ((v-f*u)/2) + Cube.tailBound u v -
      f*u^2/10-v^2/10-Cube.headMultiplier z v*(u-z)-Cube.tailMultiplier v*(z-v)+
      E+ErrorLedger.A .long*(f*u+v)/2+B*(f*u^2+v^2)/2-Cube.binnedGain z u v
  rw [Cube.posPart, Cube.posPart, max_comm 0 (v+f*u-2*f), max_comm 0 (v-f*u)]
  linarith only [hhead,hsaving,htail,hbin]

end Feedback.PointwiseAlgebra
