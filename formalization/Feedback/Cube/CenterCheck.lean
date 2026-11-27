import Feedback.Cube.JetExpr

namespace Feedback.Cube

open CubeCover (Point Box Axis)

def indexAxis (i : Fin 3) : Axis :=
  match i.val with
  | 0 => .z
  | 1 => .u
  | _ => .v

def boxVals (b : Box) (i : Fin 3) : Interval := gridBox (b.coord (indexAxis i))

def realVals (p : Point) (i : Fin 3) : ℝ := p.coord (indexAxis i)

def midPair (x : CubeCover.Interval) : Interval := ⟨x.midpoint, x.midpoint⟩

def centerVals (b : Box) (i : Fin 3) : Interval := midPair (b.coord (indexAxis i))

theorem boxVals_sound {b : Box} {p : Point} (hp : b.Contains p) :
    ∀ i, (boxVals b i).Contains (realVals p i) := by
  intro i
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2

theorem centerVals_sound (b : Box) :
    ∀ i, (centerVals b i).Contains (realVals b.center i) := by
  intro i
  fin_cases i <;> exact ⟨le_rfl, le_rfl⟩

def centeredPart (s : Interval) (coord : CubeCover.Interval) : ℤ :=
  (s.mul ((gridBox coord).sub (midPair coord))).hi

private theorem part_sound {d x : ℝ} {s : Interval} {v : CubeCover.Interval}
    (hd : s.Contains d) (hx : v.Contains x) :
    d * (x-CubeCover.decode v.midpoint) ≤ Interval.value (centeredPart s v) := by
  have hm : (midPair v).Contains (CubeCover.decode v.midpoint) := ⟨le_rfl, le_rfl⟩
  exact (Interval.mul_sound hd (Interval.sub_sound (show (gridBox v).Contains x from hx) hm)).2

def centeredUpper (b : Box) (j : Jet) (center : ℤ) : ℤ :=
  center + centeredPart (j.d .z) b.z + centeredPart (j.d .u) b.u + centeredPart (j.d .v) b.v

theorem centeredUpper_sound {b : Box} {j : Jet} {F : Point → ℝ} (h : Sound b F j)
    {center : ℤ} (hc : F b.center ≤ Interval.value center)
    (p : Point) (hp : b.Contains p) : F p ≤ Interval.value (centeredUpper b j center) := by
  let c := b.center
  let a : Point := ⟨p.z,c.u,c.v⟩
  let q : Point := ⟨p.z,p.u,c.v⟩
  have hm := CubeCover.Box.center_mem hp
  have ha : b.Contains a := ⟨hp.1,hm.2.1,hm.2.2⟩
  have hq : b.Contains q := ⟨hp.1,hp.2.1,hm.2.2⟩
  obtain ⟨dz, hdz, hz⟩ := h.slope .z c a hm ha ⟨rfl,rfl⟩
  obtain ⟨du, hdu, hu⟩ := h.slope .u a q ha hq ⟨rfl,rfl⟩
  obtain ⟨dv, hdv, hv⟩ := h.slope .v q p hq hp ⟨rfl,rfl⟩
  have bz : F a - F c ≤ Interval.value (centeredPart (j.d .z) b.z) :=
    hz.trans_le (part_sound hdz hp.1)
  have bu : F q - F a ≤ Interval.value (centeredPart (j.d .u) b.u) :=
    hu.trans_le (part_sound hdu hp.2.1)
  have bv : F p - F q ≤ Interval.value (centeredPart (j.d .v) b.v) :=
    hv.trans_le (part_sound hdv hp.2.2)
  change F c ≤ _ at hc
  simp only [centeredUpper, Interval.value_add]
  linarith only [bz,bu,bv,hc]

/-- Natural upper bound and centered upper bound of the same expression on
the whole closed box. Both denominators and any centered value are checked. -/
def baseUpper (b : Box) (e : Expr (Fin 3)) : Option ℤ := do
  let j ← Expr.encloseJet (fun i => Jet.coordinate b (indexAxis i)) e
  let c ← Expr.enclose (centerVals b) e
  return min j.v.hi (centeredUpper b j c.hi)

theorem baseUpper_sound {b : Box} {e : Expr (Fin 3)} {upper : ℤ}
    (h : baseUpper b e = some upper) (p : Point) (hp : b.Contains p) :
    e.real (realVals p) ≤ Interval.value upper := by
  cases hj : Expr.encloseJet (fun i => Jet.coordinate b (indexAxis i)) e with
  | none => simp [baseUpper, hj] at h
  | some j =>
    cases hc : Expr.enclose (centerVals b) e with
    | none => simp [baseUpper, hj, hc] at h
    | some c =>
      simp [baseUpper, hj, hc] at h
      subst upper
      have hjet := Expr.encloseJet_sound (fun i => sound_coordinate b (indexAxis i)) e j hj
      have hcen := (Expr.enclose_sound (centerVals_sound b) hc).2
      rw [Interval.value_min]
      exact le_min ((hjet.range p hp).2) (centeredUpper_sound hjet hcen p hp)

end Feedback.Cube
