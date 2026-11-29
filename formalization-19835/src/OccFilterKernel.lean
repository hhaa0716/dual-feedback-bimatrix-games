import OccFilterTail
import OccKernelPhysical

/-! The kernel form of the all-time comparison. Prehistory of positive
excess is zero, so the infinite geometric lag law reduces exactly to the
finite sum up to the observed cell. -/
noncomputable section
open scoped BigOperators
namespace Feedback.OccFilter

variable {m n : ℕ} {value : ℝ} (c : Clock)
  (z : MatrixRun m n c.K c.T (c.D m) c.h accuracy value)

theorem kernel_eq_outerExcess (i : ℕ) :
    OccKernel.M c (pastExcess z.rawSlope i) 0 = outerExcess c z i := by
  unfold OccKernel.M OccKernel.weightedKernel outerExcess
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact geomExcess_eq_tsum (rate c.h k.val) i z.rawSlope

theorem floor_of_kernel (hm : 0 < m) (hv : accuracy < value)
    {t : ℝ} (ht : t ∈ Set.Icc 0 c.S)
    (hB : 164/10000 ≤ OccKernel.M c (pastExcess z.rawSlope (MatrixRun.physicalIndex c t)) 0) :
    17/64 < MatrixRun.paperFullTail c z t := by
  rw [kernel_eq_outerExcess] at hB
  exact floor_of_excess c z hm hv ht hB

end Feedback.OccFilter
