import Feedback.TailCurvature
import Feedback.Cube.Objective

/-! Identification of both terms of the rigorous unit-tail bound with the
real cube objective applied to the same head and tail means. -/
noncomputable section
namespace Feedback.TailCurvature

theorem potential_eq_cube (v : ℝ) : potential v = Cube.tailPotential v := by
  change 0.0151255 + 0.0162354*(v-1)
    - 0.0116521*((max (v-3/4) 0)^2 - (max (v-5/4) 0)^2)
    - 0.002913*((max (v-1) 0)^2 - (max (v-3/2) 0)^2)
    - 0.0156244*((max (v-5/4) 0)^2 - (max (v-7/4) 0)^2) = _
  unfold Cube.tailPotential Cube.hingeDifference Cube.posPart
  rw [show v-1+1/4 = v-3/4 by ring, show v-1-1/4 = v-5/4 by ring,
    show v-5/4+1/4 = v-1 by ring, show v-5/4-1/4 = v-3/2 by ring,
    show v-3/2+1/4 = v-5/4 by ring, show v-3/2-1/4 = v-7/4 by ring]
  rw [max_comm (0:ℝ) (v-3/4), max_comm (0:ℝ) (v-5/4), max_comm (0:ℝ) (v-1), max_comm (0:ℝ) (v-3/2), max_comm (0:ℝ) (v-7/4)]
  ring

theorem half_phi_eq_cube (z v : ℝ) :
    phi z v/2 = -(1/5-ErrorLedger.B .long)*v^2/2-Cube.tailMultiplier v*(z-v) := by
  unfold phi Cube.tailMultiplier
  rw [potential_eq_cube]
  change (-(1/5-B)*v^2-(1/4-v/40+2*Cube.tailPotential v)*(z-v))/2 =
    -(1/5-B)*v^2/2-(1/8-v/80+Cube.tailPotential v)*(z-v)
  ring

theorem tail_bound_eq_cube {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    let d := max (v-u) 0
    let w := d/(4*v)
    d^2*((1+w)^2+(1-4*w)*(1+tailK w gamma))/(64*tailDen w (tailK w gamma)) =
      Cube.tailBound u v := by
  simp only [Cube.tailBound, Cube.tailRatio_eq hu hv, Cube.posPart, max_comm 0 (v-u),
    Cube.tailK_eq, gamma, tailDen]

end Feedback.TailCurvature

