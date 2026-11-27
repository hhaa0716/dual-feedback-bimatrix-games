import HostCost.HostInitialExecution

/-! The three outer routes, projected before instantiation with large
arithmetic kernels. -/
namespace Feedback.HostControl
variable {G L R P Q : Type}

theorem result_cases (d : Driver G L R P Q) :
    let g := d.input.value
    let a := (d.rowSecurity g).value
    let b := (d.colSecurity g).value
    (solve d).result =
    if (d.rowHigh a).value then (d.finishLeft (d.rowFilter g a).result).value
    else if (d.colHigh b).value then (d.finishRight (d.colFilter g b).result).value
    else some (d.cross a b).value := by
  dsimp only
  unfold solve
  dsimp only
  split <;> first | rfl | split <;> rfl
end Feedback.HostControl

namespace Feedback.HostInitialExecution
open HostExplicitInput HostOutput HostControl HostSecurity
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem driver_choices (s : Source m n) (f : Oriented m n) (g : Flipped m n) :
    let tab := (prepare s).value
    let a := (security s.R).value
    let b := (security (fun j i => s.C i j)).value
    (solve (driver s f g)).result =
      if (high a).value then (f tab (row a)).result
      else if (high b).value then (g tab (row b)).result.map Prod.swap
      else some (col b,col a) := by
  rw [result_cases]
  simp only [driver,finish_value,pack_value]

theorem mathematical_choices (g : ApproximateRun.Game m n)
    (r : ApproximateLP.Certificate g.R ApproximateRun.error)
    (d : ApproximateLP.Certificate g.flip.R ApproximateRun.error) :
    ApproximateRun.dispatch g r d =
      if ApproximateGates.s < r.upper then ApproximateRun.filter g Clock.long ⟨r.x,r.x_nonneg,r.x_sum⟩
      else if ApproximateGates.s < d.upper then
        (ApproximateRun.filter g.flip Clock.long ⟨d.x,d.x_nonneg,d.x_sum⟩).map Prod.swap
      else some (d.y,r.y) := rfl

end Feedback.HostInitialExecution

