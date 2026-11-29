import Feedback.Cube.Cover

/-! Dyadic roots for the post-burn region. The lower v endpoint 17/64 is exact at scale 2^40. -/
namespace Feedback.Cube.New35
open CubeCover (Point Branch Box)

def root (br : Branch) : Box :=
  { CubeCover.roots br with v := ⟨17 * (CubeCover.scale / 64), 4 * CubeCover.scale⟩ }

def InsideDomain (p : Point) : Prop := CubeCover.InsideCube p ∧ 17/64 ≤ p.v

theorem restricted_roots_cover {p : Point} (hp : InsideDomain p) :
    ∃ br, (root br).Contains p ∧ (CubeCover.roots br).Contains p := by
  obtain ⟨br, horig⟩ := CubeCover.roots_cover hp.1
  refine ⟨br, ⟨horig.1, horig.2.1, ?_⟩, horig⟩
  have hh := hp.1.2.2.2
  have hl := hp.2
  norm_num [root, CubeCover.Interval.Contains, CubeCover.decode, CubeCover.scale] at hl ⊢
  exact ⟨hl, hh⟩

end Feedback.Cube.New35
