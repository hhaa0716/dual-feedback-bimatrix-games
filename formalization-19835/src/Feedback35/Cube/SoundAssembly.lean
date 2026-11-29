import Feedback35.Cube.Geometry
import Feedback35.Cube.RefineCheck
import Feedback35.Cube.LeafCheck

namespace Feedback.Cube.New35
open CubeCover (Point Branch Box Trace)

/-- All points of the continuous region are covered whenever each terminal box
of the five trees passes the sound fixed-point test. Leaf labels carry no data. -/
theorem checked_restricted_bound (trees : Branch → Trace Unit) (limit : ℤ)
    (ok : ∀ br, CubeCover.check (fun br b _ => checkObjective br b limit) br (root br) (trees br) = true)
    (p : Point) (hp : InsideDomain p) : finalObjective p.z p.u p.v ≤ Interval.value limit := by
  obtain ⟨br, hr, horig⟩ := restricted_roots_cover hp
  have h := CubeCover.check_sound (fun br b (_ : Unit) => checkObjective br b limit) br (root br) (trees br)
    (fun q => 0 ≤ q.u → BranchExpr.branchRange br q.z →
      finalObjective q.z q.u q.v ≤ Interval.value limit) (ok br)
    (fun _ _ h q hq hu hz => checkObjective_sound h q hq hu hz) p hr
  exact h (by linarith [hp.1.2.1.1]) (BranchExpr.range_of_root br p horig)

/-- The same conclusion allows extra checked bisections at terminal boxes. -/
theorem checked_refined_bound (trees : Branch → Trace Unit) (limit : ℤ) (depth : ℕ)
    (ok : ∀ br, CubeCover.check
      (fun br b _ => refineCheck (fun i c => checkObjective i c limit) depth br b)
      br (root br) (trees br) = true)
    (p : Point) (hp : InsideDomain p) : finalObjective p.z p.u p.v ≤ Interval.value limit := by
  obtain ⟨br, hr, horig⟩ := restricted_roots_cover hp
  let P := fun q : Point => 0 ≤ q.u → BranchExpr.branchRange br q.z →
    finalObjective q.z q.u q.v ≤ Interval.value limit
  have base : ∀ b, checkObjective br b limit = true → ∀ q, b.Contains q → P q :=
    fun _ h q hq hu hz => checkObjective_sound h q hq hu hz
  have h := CubeCover.check_sound _ br (root br) (trees br) P (ok br)
    (fun b _ => refineCheck_sound (leaf := fun i c => checkObjective i c limit) base depth b) p hr
  exact h (by linarith [hp.1.2.1.1]) (BranchExpr.range_of_root br p horig)

end Feedback.Cube.New35
