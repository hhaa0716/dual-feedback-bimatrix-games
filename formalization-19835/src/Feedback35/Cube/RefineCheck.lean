import Feedback.Cube.Cover

/-! A terminal box of an externally suggested subdivision may be subdivided
further if its recomputed Lean enclosure is inconclusive. Every accepted path
still ends with a successful ordinary leaf check on a covering box. -/
namespace Feedback.Cube.New35
open CubeCover (Axis Box Branch Point)

private def widestAxis (b : Box) : Axis :=
  let z := b.z.hi - b.z.lo
  let u := b.u.hi - b.u.lo
  let v := b.v.hi - b.v.lo
  if z ≥ u ∧ z ≥ v then .z else if u ≥ v then .u else .v

def refineCheck (leaf : Branch → Box → Bool) : ℕ → Branch → Box → Bool
  | 0, br, b => leaf br b
  | n+1, br, b => leaf br b ||
      (refineCheck leaf n br (b.left (widestAxis b)) && refineCheck leaf n br (b.right (widestAxis b)))

theorem refineCheck_sound {leaf : Branch → Box → Bool} {br : Branch} {P : Point → Prop}
    (sound : ∀ b, leaf br b = true → ∀ p, b.Contains p → P p)
    (n : ℕ) (b : Box) (h : refineCheck leaf n br b = true) (p : Point) (hp : b.Contains p) : P p := by
  induction n generalizing b with
  | zero => exact sound b h p hp
  | succ n ih =>
    change (leaf br b || (_ && _)) = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact sound b h p hp
    · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      rcases b.contains_left_or_right hp (widestAxis b) with hp | hp
      · exact ih _ hl hp
      · exact ih _ hr hp

end Feedback.Cube.New35
