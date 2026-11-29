import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Data.Real.Basic

/-!
The cover geometry used by the 03A integer verifier. Integer endpoints stand for
multiples of 2⁻⁴⁰, while the points covered by the trees have real coordinates.
Both children of each split are checked, including their common boundary.
-/

namespace Feedback.CubeCover

def scale : ℤ := 2 ^ 40

noncomputable def decode (i : ℤ) : ℝ := (i : ℝ) / (scale : ℝ)

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

structure Box where
  z : Interval
  u : Interval
  v : Interval
  deriving DecidableEq, Repr

structure Point where
  z : ℝ
  u : ℝ
  v : ℝ

def Interval.Contains (i : Interval) (x : ℝ) : Prop :=
  decode i.lo ≤ x ∧ x ≤ decode i.hi

def Box.Contains (b : Box) (p : Point) : Prop :=
  b.z.Contains p.z ∧ b.u.Contains p.u ∧ b.v.Contains p.v

def Interval.midpoint (i : Interval) : ℤ := i.lo + (i.hi - i.lo) / 2

def Interval.left (i : Interval) : Interval := ⟨i.lo, i.midpoint⟩

def Interval.right (i : Interval) : Interval := ⟨i.midpoint, i.hi⟩

theorem Interval.contains_left_or_right {i : Interval} {x : ℝ} (hx : i.Contains x) :
    i.left.Contains x ∨ i.right.Contains x := by
  rcases le_total x (decode i.midpoint) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

inductive Axis where
  | z | u | v
  deriving DecidableEq, Repr

def Box.left (b : Box) : Axis → Box
  | .z => { b with z := b.z.left }
  | .u => { b with u := b.u.left }
  | .v => { b with v := b.v.left }

def Box.right (b : Box) : Axis → Box
  | .z => { b with z := b.z.right }
  | .u => { b with u := b.u.right }
  | .v => { b with v := b.v.right }

theorem Box.contains_left_or_right {b : Box} {p : Point} (hp : b.Contains p) (a : Axis) :
    (b.left a).Contains p ∨ (b.right a).Contains p := by
  obtain ⟨hz, hu, hv⟩ := hp
  cases a with
  | z =>
    rcases Interval.contains_left_or_right hz with h | h
    · exact Or.inl ⟨h, hu, hv⟩
    · exact Or.inr ⟨h, hu, hv⟩
  | u =>
    rcases Interval.contains_left_or_right hu with h | h
    · exact Or.inl ⟨hz, h, hv⟩
    · exact Or.inr ⟨hz, h, hv⟩
  | v =>
    rcases Interval.contains_left_or_right hv with h | h
    · exact Or.inl ⟨hz, hu, h⟩
    · exact Or.inr ⟨hz, hu, h⟩

inductive Branch where
  | b0 | b1 | b2 | b3 | b4
  deriving DecidableEq, Repr

private def sides : Interval := ⟨scale / 4, 4 * scale⟩

private def slab : Branch → Interval
  | .b0 => ⟨scale / 4, 3 * scale / 4⟩
  | .b1 => ⟨3 * scale / 4, 7 * scale / 8⟩
  | .b2 => ⟨7 * scale / 8, scale⟩
  | .b3 => ⟨scale, 15 * scale / 8⟩
  | .b4 => ⟨15 * scale / 8, 4 * scale⟩

def roots (br : Branch) : Box := ⟨slab br, sides, sides⟩

def InsideCube (p : Point) : Prop :=
  (1 / 4 ≤ p.z ∧ p.z ≤ 4) ∧ (1 / 4 ≤ p.u ∧ p.u ≤ 4) ∧ (1 / 4 ≤ p.v ∧ p.v ≤ 4)

private theorem side_contains_of {x : ℝ} (h : 1 / 4 ≤ x ∧ x ≤ 4) : sides.Contains x := by
  norm_num [sides, Interval.Contains, decode, scale] at h ⊢
  exact h

theorem roots_cover {p : Point} (hp : InsideCube p) : ∃ br, (roots br).Contains p := by
  obtain ⟨hz, hu, hv⟩ := hp
  have hy := side_contains_of hu
  have hw := side_contains_of hv
  rcases le_total p.z (3 / 4) with h1 | h1
  · refine ⟨.b0, ⟨?_, hy, hw⟩⟩
    norm_num [roots, slab, Interval.Contains, decode, scale] at h1 hz ⊢
    exact ⟨hz.1, h1⟩
  rcases le_total p.z (7 / 8) with h2 | h2
  · refine ⟨.b1, ⟨?_, hy, hw⟩⟩
    norm_num [roots, slab, Interval.Contains, decode, scale] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  rcases le_total p.z 1 with h3 | h3
  · refine ⟨.b2, ⟨?_, hy, hw⟩⟩
    norm_num [roots, slab, Interval.Contains, decode, scale] at h2 h3 ⊢
    exact ⟨h2, h3⟩
  rcases le_total p.z (15 / 8) with h4 | h4
  · refine ⟨.b3, ⟨?_, hy, hw⟩⟩
    norm_num [roots, slab, Interval.Contains, decode, scale] at h3 h4 ⊢
    exact ⟨h3, h4⟩
  · refine ⟨.b4, ⟨?_, hy, hw⟩⟩
    norm_num [roots, slab, Interval.Contains, decode, scale] at hz h4 ⊢
    exact ⟨h4, hz.2⟩

inductive Trace (α : Type) where
  | leaf (value : α)
  | split (axis : Axis) (left right : Trace α)
  deriving Inhabited

def check (accept : Branch → Box → α → Bool) (br : Branch) (box : Box) : Trace α → Bool
  | .leaf value => accept br box value
  | .split axis l r =>
    check accept br (box.left axis) l && check accept br (box.right axis) r

/-- Each predicate in this conjunction receives its actual box, obtained by
replaying the split path starting at the root. -/
def ForLeaves (P : Box → α → Prop) (box : Box) : Trace α → Prop
  | .leaf value => P box value
  | .split a l r => ForLeaves P (box.left a) l ∧ ForLeaves P (box.right a) r

theorem check_iff_forLeaves (accept : Branch → Box → α → Bool) (br : Branch)
    (box : Box) (t : Trace α) :
    check accept br box t = true ↔ ForLeaves (fun b a => accept br b a = true) box t := by
  induction t generalizing box with
  | leaf value => rfl
  | split axis l r ihl ihr => simp [check, ForLeaves, ihl, ihr]

theorem forLeaves_sound (P : Point → Prop) (box : Box) (t : Trace α)
    (valid : ForLeaves (fun b _ => ∀ p, b.Contains p → P p) box t)
    (p : Point) (hp : box.Contains p) : P p := by
  induction t generalizing box with
  | leaf value => exact valid p hp
  | split axis l r ihl ihr =>
    rcases box.contains_left_or_right hp axis with h | h
    · exact ihl _ valid.1 h
    · exact ihr _ valid.2 h

theorem check_sound (accept : Branch → Box → α → Bool) (br : Branch) (box : Box)
    (t : Trace α) (P : Point → Prop) (valid : check accept br box t = true)
    (sound : ∀ b record, accept br b record = true → ∀ p, b.Contains p → P p)
    (p : Point) (hp : box.Contains p) : P p := by
  induction t generalizing box with
  | leaf value => exact sound box value valid p hp
  | split axis l r ihl ihr =>
    have hh := Bool.and_eq_true_iff.mp valid
    rcases box.contains_left_or_right hp axis with h | h
    · exact ihl _ hh.1 h
    · exact ihr _ hh.2 h

/-- Assembly theorem when the box evaluator has one uniform correctness
theorem. For an exported fixed tree `fullCube_of_leaves` is another interface. -/
theorem fullCube_sound (accept : Branch → Box → α → Bool) (trees : Branch → Trace α)
    (F : Point → ℝ) (target : ℝ)
    (certified : ∀ br, check accept br (roots br) (trees br) = true)
    (leafSound : ∀ br box record, accept br box record = true →
      ∀ p, box.Contains p → F p ≤ target) (p : Point) (hp : InsideCube p) :
    F p ≤ target := by
  obtain ⟨br, hb⟩ := roots_cover hp
  exact check_sound accept br (roots br) (trees br) _ (certified br) (leafSound br) p hb

theorem fullCube_of_leaves (trees : Branch → Trace α) (F : Point → ℝ) (target : ℝ)
    (valid : ∀ br, ForLeaves (fun b _ => ∀ p, b.Contains p → F p ≤ target) (roots br) (trees br))
    (p : Point) (hp : InsideCube p) : F p ≤ target := by
  obtain ⟨br, hb⟩ := roots_cover hp
  exact forLeaves_sound _ _ _ (valid br) _ hb

theorem forLeaves_combine {P Q R : Box → α → Prop} (b : Box) (t : Trace α)
    (combine : ∀ box record, P box record → Q box record → R box record)
    (hP : ForLeaves P b t) (hQ : ForLeaves Q b t) : ForLeaves R b t := by
  induction t generalizing b with
  | leaf value => exact combine b value hP hQ
  | split axis l r ihl ihr => exact ⟨ihl _ hP.1 hQ.1, ihr _ hP.2 hQ.2⟩

/-- For a trace exporting integer upper endpoints, check their threshold with
the kernel, and separately supply an enclosure proof for each actual leaf. -/
theorem fullCube_of_recorded_bounds (trees : Branch → Trace ℤ) (F : Point → ℝ)
    (limit : ℤ)
    (certified : ∀ br, check (fun _ _ q => decide (q ≤ limit)) br (roots br) (trees br) = true)
    (enclosed : ∀ br, ForLeaves (fun b q => ∀ p, b.Contains p → F p ≤ decode q)
      (roots br) (trees br)) (p : Point) (hp : InsideCube p) : F p ≤ decode limit := by
  apply fullCube_of_leaves trees _ _ _ p hp
  intro br
  apply forLeaves_combine (P := fun _ q => decide (q ≤ limit) = true)
    (Q := fun b q => ∀ x, b.Contains x → F x ≤ decode q)
  · intro box q hq hbox x hx
    apply (hbox x hx).trans
    apply div_le_div_of_nonneg_right
    · exact_mod_cast of_decide_eq_true hq
    · norm_num [scale]
  · exact (check_iff_forLeaves _ br _ _).mp (certified br)
  · exact enclosed br

/-- The upper endpoint of the product of two closed real intervals. -/
noncomputable def upperProduct (l h a b : ℝ) : ℝ :=
  max (max (l * a) (l * b)) (max (h * a) (h * b))

theorem mul_le_upperProduct {l h a b x y : ℝ} (hx : l ≤ x ∧ x ≤ h) (hy : a ≤ y ∧ y ≤ b) :
    x * y ≤ upperProduct l h a b := by
  unfold upperProduct
  rcases le_total y 0 with hneg | hpos
  · have upper := mul_le_mul_of_nonpos_right hx.1 hneg
    rcases le_total l 0 with hl | hl
    · exact upper.trans ((mul_le_mul_of_nonpos_left hy.1 hl).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
    · exact upper.trans ((mul_le_mul_of_nonneg_left hy.2 hl).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  · have upper := mul_le_mul_of_nonneg_right hx.2 hpos
    rcases le_total h 0 with hh | hh
    · exact upper.trans ((mul_le_mul_of_nonpos_left hy.1 hh).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact upper.trans ((mul_le_mul_of_nonneg_left hy.2 hh).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

def Point.coord (p : Point) : Axis → ℝ
  | .z => p.z
  | .u => p.u
  | .v => p.v

def Box.coord (b : Box) : Axis → Interval
  | .z => b.z
  | .u => b.u
  | .v => b.v

def AgreeOff (a : Axis) (p q : Point) : Prop :=
  match a with
  | .z => p.u = q.u ∧ p.v = q.v
  | .u => p.z = q.z ∧ p.v = q.v
  | .v => p.z = q.z ∧ p.u = q.u

noncomputable def Box.center (b : Box) : Point :=
  ⟨decode b.z.midpoint, decode b.u.midpoint, decode b.v.midpoint⟩

private theorem decode_mono {x y : ℤ} (h : x ≤ y) : decode x ≤ decode y := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast h
  · norm_num [scale]

theorem Interval.midpoint_mem {i : Interval} {x : ℝ} (hx : i.Contains x) :
    i.Contains (decode i.midpoint) := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have h : i.lo ≤ i.hi := by
    exact_mod_cast (div_le_div_iff_of_pos_right hs).mp (hx.1.trans hx.2)
  constructor <;> apply decode_mono <;> dsimp [Interval.midpoint] <;> omega

theorem Box.center_mem {b : Box} {p : Point} (hp : b.Contains p) : b.Contains b.center :=
  ⟨Interval.midpoint_mem hp.1, Interval.midpoint_mem hp.2.1, Interval.midpoint_mem hp.2.2⟩

/-- Secant bounds on each coordinate line. These make sense across the kinks
of positive part and minimum, with no requirement of ordinary differentiability
at those points. -/
def SlopeBounds (F : Point → ℝ) (b : Box) (slope : Axis → Interval) : Prop :=
  ∀ (a : Axis) (p q : Point), b.Contains p → b.Contains q → AgreeOff a p q →
    ∃ d, (slope a).Contains d ∧ F q - F p = d * (q.coord a - p.coord a)

noncomputable def centeredTerm (s x : Interval) : ℝ :=
  upperProduct (decode s.lo) (decode s.hi)
    (decode x.lo - decode x.midpoint) (decode x.hi - decode x.midpoint)

private theorem term_bound {s i : Interval} {d x : ℝ}
    (hd : s.Contains d) (hx : i.Contains x) :
    d * (x - decode i.midpoint) ≤ centeredTerm s i :=
  mul_le_upperProduct hd ⟨sub_le_sub_right hx.1 _, sub_le_sub_right hx.2 _⟩

/-- Centered enclosure used for upper pruning. An independently justified set
of slope intervals and the center-value enclosure suffice on a closed box. -/
theorem centered_upper (F : Point → ℝ) (box : Box) (slope : Axis → Interval)
    (bound : SlopeBounds F box slope) (centerUpper : ℝ) (hCenter : F box.center ≤ centerUpper)
    (p : Point) (hp : box.Contains p) :
    F p ≤ centerUpper + centeredTerm (slope .z) box.z +
      centeredTerm (slope .u) box.u + centeredTerm (slope .v) box.v := by
  let c := box.center
  let first : Point := ⟨p.z, c.u, c.v⟩
  let second : Point := ⟨p.z, p.u, c.v⟩
  have hc := Box.center_mem hp
  have h1 : box.Contains first := ⟨hp.1, hc.2.1, hc.2.2⟩
  have h2 : box.Contains second := ⟨hp.1, hp.2.1, hc.2.2⟩
  obtain ⟨dz, hdz, ez⟩ := bound .z c first hc h1 ⟨rfl,rfl⟩
  obtain ⟨du, hdu, eu⟩ := bound .u first second h1 h2 ⟨rfl,rfl⟩
  obtain ⟨dv, hdv, ev⟩ := bound .v second p h2 hp ⟨rfl,rfl⟩
  have bz : F first - F c ≤ centeredTerm (slope .z) box.z := ez.trans_le (term_bound hdz hp.1)
  have bu : F second - F first ≤ centeredTerm (slope .u) box.u :=
    eu.trans_le (term_bound hdu hp.2.1)
  have bv : F p - F second ≤ centeredTerm (slope .v) box.v := ev.trans_le (term_bound hdv hp.2.2)
  calc F p = F c + (F first - F c) + (F second - F first) + (F p - F second) := by abel
       _ ≤ _ := add_le_add (add_le_add (add_le_add hCenter bz) bu) bv

end Feedback.CubeCover
