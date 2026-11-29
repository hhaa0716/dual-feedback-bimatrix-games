import Feedback.Cube.Objective
import Feedback.BaselineLambda
import Feedback.PotentialFunctions

/-! Identifications between the time-integral potentials and the real functions
used to check the long-clock cube. -/
namespace Feedback.PotentialCubeNames

theorem gate_eq (z : ℝ) : Cube.gate z = paperGateFactor z := by
  simp only [Cube.gate,Cube.posPart,paperGateFactor,max_comm (0 : ℝ)]

theorem theta_eq (z : ℝ) :
    min (1/2) (4*Cube.posPart (z-3/4)) = BaselineLambda.θ z := by
  simp only [Cube.posPart,BaselineLambda.θ,max_comm (0 : ℝ)]

theorem headPotential_eq (z v : ℝ) : Cube.headPotential z v = PotentialFunctions.P z v := by
  simp only [Cube.headPotential,Cube.posPart,max_comm (0 : ℝ),PotentialFunctions.P,
    PotentialFunctions.p₁,PotentialFunctions.p₂,PotentialFunctions.p₃]
  ring

theorem headMultiplier_eq (z v : ℝ) :
    Cube.headMultiplier z v = BaselineLambda.Λ z v + PotentialFunctions.P z v := by
  simp only [Cube.headMultiplier,gate_eq,Cube.posPart,max_comm (0 : ℝ),BaselineLambda.Λ,
    BaselineLambda.correction_eq,headPotential_eq]

theorem tailPotential_eq (v : ℝ) : Cube.tailPotential v = PotentialFunctions.Q .long v := by
  change Cube.tailPotential v = 0.0151255 + 0.0162354*(v-1)
    - 0.0116521*((max (v-3/4) 0)^2-(max (v-5/4) 0)^2)
    - 0.002913*((max (v-1) 0)^2-(max (v-3/2) 0)^2)
    - 0.0156244*((max (v-5/4) 0)^2-(max (v-7/4) 0)^2)
  simp only [Cube.tailPotential,Cube.hingeDifference,Cube.posPart,max_comm (0 : ℝ),
    show v-1+1/4=v-3/4 by ring, show v-1-1/4=v-5/4 by ring,
    show v-5/4+1/4=v-1 by ring,show v-5/4-1/4=v-3/2 by ring,
    show v-3/2+1/4=v-5/4 by ring,show v-3/2-1/4=v-7/4 by ring]
  ring

theorem tailMultiplier_eq (v : ℝ) :
    Cube.tailMultiplier v = BaselineLambda.ψ v / 2 + PotentialFunctions.Q .long v := by
  rw [Cube.tailMultiplier,tailPotential_eq,BaselineLambda.ψ]
  ring

end Feedback.PotentialCubeNames
