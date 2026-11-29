import OccBoundaryTail
import OccKernelApply

/-! Failure inequalities are only available at executed times.  The
probability that a delayed history reaches before time zero, including
the lags of the slow-tail observation and 33 uniform steps, is at most
10⁻¹⁴. All statements refer to the kernels of the actual clock. -/
noncomputable section
namespace Feedback.OccBoundary
open OccKernel

theorem outer_iterate_invalid_le {c : Clock} {t k : ℕ} (ht : SlowWarmup.P c ≤ t)
    (hk : k ≤ 33) :
    M c ((W c)^[k] (invalid t)) 0 ≤ 1/(10:ℝ)^14 :=
  boundary_bound_of_collapse ht hk (tail_iterate_le c _ (invalid_range t) k 0)

end Feedback.OccBoundary
