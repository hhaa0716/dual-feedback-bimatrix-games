import OccKernelApply
import OccKernelWinner

/-! Expected column deficits in the iterated geometric filters. -/

namespace Feedback.OccKernel

/-- At a fixed lag the column may be selected from the current state.
The comparison does not use any information about the ordering of deficits
among the scales. -/
theorem physical_deficit (c : Clock) (f : Signal) (hf : UnitSignal f) (k n : ℕ) :
    (W c)^[k+1] f n ≤ 1-(1-W c f n)^(k+1) + (k : ℝ)*errUnit c := by
  let _ : NeZero c.K := ⟨c.K_pos.ne'⟩
  apply max_deficit_of_merge (G c) k n (errUnit c)
  · exact fun i => G_unit c i f hf n
  · exact geom_merge c f hf k n

end Feedback.OccKernel
