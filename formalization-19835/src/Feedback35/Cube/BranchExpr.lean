import Feedback.Cube.Cover
import Feedback35.Cube.ElementaryExpr
import Feedback35.Cube.HeadAndTailExpr

/-! Closed-slab and endpoint-sign selection for the base expression in the
03A checker. If the small-variance half-space cuts through the box, its
general variance formula is a pointwise upper bound across the interface. -/

namespace Feedback.Cube.New35.BranchExpr

open CubeCover (Branch)
open HeadTail (TrapezoidMode)

variable {ι : Type}

def chooseMode (env : ι → Interval) (a b : Expr ι) : TrapezoidMode :=
  match a.enclose env, b.enclose env with
  | some x, some y =>
    if 0 ≤ x.lo ∧ 0 ≤ y.lo then .nonnegative
    else if x.hi ≤ 0 ∧ y.hi ≤ 0 then .nonpositive
    else .full
  | _, _ => .full

private theorem nonneg_of_lower {i : Interval} {x : ℝ} (h : i.Contains x) (hlo : 0 ≤ i.lo) :
    0 ≤ x := (show 0 ≤ Interval.value i.lo by simpa using Interval.value_mono hlo).trans h.1

private theorem nonpos_of_upper {i : Interval} {x : ℝ} (h : i.Contains x) (hhi : i.hi ≤ 0) :
    x ≤ 0 := h.2.trans (by simpa using Interval.value_mono hhi)

theorem chooseMode_valid (env : ι → Interval) (ρ : ι → ℝ) (h : ∀ i, (env i).Contains (ρ i))
    (a b : Expr ι) : (chooseMode env a b).valid (a.real ρ) (b.real ρ) := by
  cases ha : a.enclose env with
  | none => simp [chooseMode, ha, TrapezoidMode.valid]
  | some x =>
    cases hb : b.enclose env with
    | none => simp [chooseMode, ha, hb, TrapezoidMode.valid]
    | some y =>
      have hx := Expr.enclose_sound h ha
      have hy := Expr.enclose_sound h hb
      by_cases hp : 0 ≤ x.lo ∧ 0 ≤ y.lo
      · simpa only [chooseMode, ha, hb, if_pos hp, TrapezoidMode.valid] using
          And.intro (nonneg_of_lower hx hp.1) (nonneg_of_lower hy hp.2)
      by_cases hn : x.hi ≤ 0 ∧ y.hi ≤ 0
      · simpa only [chooseMode, ha, hb, if_neg hp, if_pos hn, TrapezoidMode.valid] using
          And.intro (nonpos_of_upper hx hn.1) (nonpos_of_upper hy hn.2)
      · simp [chooseMode, ha, hb, hp, hn, TrapezoidMode.valid]

def branchRange : Branch → ℝ → Prop
  | .b0, z => z ≤ 3/4
  | .b1, z => z ≤ 7/8
  | .b2, z | .b3, z | .b4, z => 7/8 ≤ z

theorem range_of_root (br : Branch) (p : CubeCover.Point) (h : (CubeCover.roots br).Contains p) :
    branchRange br p.z := by
  cases br with
  | b0 =>
    have hz := h.1.2
    change p.z ≤ CubeCover.decode (3 * CubeCover.scale / 4) at hz
    norm_num [CubeCover.decode, CubeCover.scale] at hz
    exact hz
  | b1 =>
    have hz := h.1.2
    change p.z ≤ CubeCover.decode (7 * CubeCover.scale / 8) at hz
    norm_num [CubeCover.decode, CubeCover.scale] at hz
    exact hz
  | b2 =>
    have hz := h.1.1
    change CubeCover.decode (7 * CubeCover.scale / 8) ≤ p.z at hz
    norm_num [CubeCover.decode, CubeCover.scale] at hz
    exact hz
  | b3 =>
    have hz := h.1.1
    change CubeCover.decode CubeCover.scale ≤ p.z at hz
    norm_num [CubeCover.decode, CubeCover.scale] at hz
    change 7/8 ≤ p.z
    linarith
  | b4 =>
    have hz := h.1.1
    change CubeCover.decode (15 * CubeCover.scale / 8) ≤ p.z at hz
    norm_num [CubeCover.decode, CubeCover.scale] at hz
    change 7/8 ≤ p.z
    linarith

private abbrev z : Expr (Fin 3) := .var 0
private abbrev u : Expr (Fin 3) := .var 1
private abbrev v : Expr (Fin 3) := .var 2
private abbrev q (a : ℤ) (b : ℤ := 1) : Expr (Fin 3) := .const a b

def chooseHeadTail (env : Fin 3 → Interval) : Expr (Fin 3) :=
  let f := Elementary.gateE z
  let a := HeadTail.endpointA f u v
  let b := HeadTail.endpointB f u v
  HeadTail.withTrapezoid f u v ((chooseMode env a b).term a b)

theorem chooseHeadTail_real (env : Fin 3 → Interval) (ρ : Fin 3 → ℝ)
    (h : ∀ i, (env i).Contains (ρ i)) :
    (chooseHeadTail env).real ρ = headAndTail (ρ 0) (ρ 1) (ρ 2) := by
  apply HeadTail.withTrapezoid_real
  · exact Elementary.gateE_real ρ z
  · exact TrapezoidMode.real_term _ _ _ _ (chooseMode_valid env ρ h _ _)

def lowVariance : Expr (Fin 3) := q 5 1536
def transitionVariance : Expr (Fin 3) :=
  .mul lowVariance (.square (.sub (q 1) (.minimum (q 1 2) (.mul (q 4) (.positive (.sub z (q 3 4)))))))
def highVariance : Expr (Fin 3) := .mul (Elementary.gateE z) (q 5 6144)

def chooseVariance (br : Branch) (env : Fin 3 → Interval) : Expr (Fin 3) :=
  match br with
  | .b0 => if (env 1).hi + (env 2).hi ≤ 2 * Interval.scale then
      .minimum lowVariance (Elementary.smallVarianceE u v) else lowVariance
  | .b1 => transitionVariance
  | .b2 | .b3 | .b4 => highVariance

private theorem headVariance_le (z u v : ℝ) : headVariance z u v ≤ generalVariance z := by
  unfold headVariance
  split
  · exact min_le_left _ _
  · exact le_rfl

private theorem variance_low {x : ℝ} (h : x ≤ 3/4) : generalVariance x = 5/1536 := by
  have hf := gate_eq_one (by linarith : x ≤ 7/8)
  norm_num [generalVariance, hf, posPart, max_eq_left (sub_nonpos.mpr h)]

private theorem variance_high {x : ℝ} (h : 7/8 ≤ x) : generalVariance x = gate x*(5/6144) := by
  have hx : 0 ≤ x-3/4 := by linarith
  have hphi : (1/2:ℝ) ≤ 4*(x-3/4) := by linarith
  rw [generalVariance, posPart, max_eq_right hx, min_eq_left hphi]
  ring

theorem chooseVariance_upper (br : Branch) (env : Fin 3 → Interval) (ρ : Fin 3 → ℝ)
    (h : ∀ i, (env i).Contains (ρ i)) (hr : branchRange br (ρ 0)) :
    headVariance (ρ 0) (ρ 1) (ρ 2) ≤ (chooseVariance br env).real ρ := by
  have upper := headVariance_le (ρ 0) (ρ 1) (ρ 2)
  cases br with
  | b0 =>
    change ρ 0 ≤ 3/4 at hr
    have eqv := variance_low hr
    by_cases hc : (env 1).hi + (env 2).hi ≤ 2 * Interval.scale
    · have hs : ρ 1 + ρ 2 ≤ 2 := by
        apply (add_le_add (h 1).2 (h 2).2).trans
        rw [← Interval.value_add]
        exact (Interval.value_mono hc).trans (by norm_num [Interval.value, Interval.scale])
      rw [headVariance, if_pos ⟨hr, hs⟩, eqv]
      norm_num [chooseVariance, hc, Expr.real, lowVariance, Elementary.smallVarianceE_real, q, u, v]
    · rw [eqv] at upper
      simpa [chooseVariance, hc, lowVariance, Expr.real, q] using upper
  | b1 =>
    have hf := gate_eq_one hr
    simpa [chooseVariance, transitionVariance, lowVariance, Expr.real, q, z, generalVariance,
      hf, posPart] using upper
  | b2 | b3 | b4 =>
    rw [variance_high hr] at upper
    simpa [chooseVariance, highVariance, Expr.real, q, z] using upper

def selectedBase (br : Branch) (env : Fin 3 → Interval) : Expr (Fin 3) :=
  Elementary.baseE z u v (chooseHeadTail env) (chooseVariance br env)

/-- The selected expression covers the actual base, including points on every
shared z boundary and on the oblique variance interface u+v=2. -/
theorem base_le_selected (br : Branch) (env : Fin 3 → Interval) (ρ : Fin 3 → ℝ)
    (h : ∀ i, (env i).Contains (ρ i)) (hr : branchRange br (ρ 0)) :
    baseValue (ρ 0) (ρ 1) (ρ 2) ≤ (selectedBase br env).real ρ := by
  unfold selectedBase
  rw [Elementary.baseE_real ρ z u v _ _ (chooseHeadTail_real env ρ h)]
  change baseWithVariance _ _ _ _ ≤ baseWithVariance _ _ _ _
  have hvar := chooseVariance_upper br env ρ h hr
  have hh := div_le_div_of_nonneg_right hvar variance_denominator_pos.le
  unfold baseWithVariance
  dsimp only [z, u, v, Expr.real]
  linarith

theorem selected_encloses_base (br : Branch) (env : Fin 3 → Interval) (ρ : Fin 3 → ℝ)
    (h : ∀ i, (env i).Contains (ρ i)) (hr : branchRange br (ρ 0)) (out : Interval)
    (ok : (selectedBase br env).enclose env = some out) :
    baseValue (ρ 0) (ρ 1) (ρ 2) ≤ Interval.value out.hi :=
  (base_le_selected br env ρ h hr).trans (Expr.enclose_sound h ok).2

def fixedInterval (a : CubeCover.Interval) : Interval := ⟨a.lo, a.hi⟩

def envOfBox (b : CubeCover.Box) : Fin 3 → Interval :=
  ![fixedInterval b.z, fixedInterval b.u, fixedInterval b.v]

noncomputable def coords (p : CubeCover.Point) : Fin 3 → ℝ := ![p.z, p.u, p.v]

theorem mem_fixed {a : CubeCover.Interval} {x : ℝ} (h : a.Contains x) :
    (fixedInterval a).Contains x := h

theorem coords_enclosed {p : CubeCover.Point} {b : CubeCover.Box} (h : b.Contains p) :
    ∀ i, (envOfBox b i).Contains (coords p i) := by
  intro i
  fin_cases i
  · exact mem_fixed h.1
  · exact mem_fixed h.2.1
  · exact mem_fixed h.2.2

/-- This cheap check makes a leaf's slab precondition executable, independent
of how the trace represented its ancestors. -/
def rangeOK (br : Branch) (b : CubeCover.Box) : Bool :=
  match br with
  | .b0 => decide (b.z.hi ≤ 3*CubeCover.scale/4)
  | .b1 => decide (b.z.hi ≤ 7*CubeCover.scale/8)
  | .b2 | .b3 | .b4 => decide (7*CubeCover.scale/8 ≤ b.z.lo)

theorem rangeOK_sound (br : Branch) (b : CubeCover.Box) (p : CubeCover.Point)
    (ok : rangeOK br b = true) (h : b.Contains p) : branchRange br p.z := by
  have hz := mem_fixed h.1
  cases br with
  | b0 =>
    have hbound : b.z.hi ≤ 3*CubeCover.scale/4 := of_decide_eq_true ok
    exact hz.2.trans ((Interval.value_mono hbound).trans (by
      norm_num [Interval.value, Interval.scale, CubeCover.scale]))
  | b1 =>
    have hbound : b.z.hi ≤ 7*CubeCover.scale/8 := of_decide_eq_true ok
    exact hz.2.trans ((Interval.value_mono hbound).trans (by
      norm_num [Interval.value, Interval.scale, CubeCover.scale]))
  | b2 | b3 | b4 =>
    have hbound : 7*CubeCover.scale/8 ≤ b.z.lo := of_decide_eq_true ok
    apply le_trans _ ((Interval.value_mono hbound).trans hz.1)
    norm_num [Interval.value, Interval.scale, CubeCover.scale, branchRange]

theorem real_base_on_box (br : Branch) (b : CubeCover.Box) (out : Interval)
    (hRange : rangeOK br b = true)
    (hEval : (selectedBase br (envOfBox b)).enclose (envOfBox b) = some out)
    (p : CubeCover.Point) (hp : b.Contains p) :
    baseValue p.z p.u p.v ≤ Interval.value out.hi :=
  selected_encloses_base br _ _ (coords_enclosed hp) (rangeOK_sound br b p hRange hp) out hEval

end Feedback.Cube.New35.BranchExpr
