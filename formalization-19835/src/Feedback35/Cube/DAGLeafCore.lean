import Feedback35.Cube.DAGProgramSpecs
import Feedback35.Cube.LeafCheck

namespace Feedback.Cube.New35.DAG

open Feedback.Cube.DAG (interval jet interval_eq_expansion jet_eq_expansion)
open CubeCover (Branch Box Point)
open Programs (z u v f endpointA endpointB varianceExpr trapezoidMode baseExpr gainExpr)

/-- Each slot is indexed by the exact source-level expression it implements. -/
structure Library where
  A : Program endpointA
  B : Program endpointB
  cap : Program (Gain.varianceCapE u)
  fallback : Program (Gain.fallbackE z u v)
  base : (v : Fin 4) → (m : Fin 3) → Program (baseExpr v m)
  gain : (v : Fin 4) → (i : Fin 6) → Program (gainExpr v i)

def Program.onBox (p : Program e) (env : Fin 3 → Interval) : Option Interval :=
  interval env p.code p.result

def Program.onJet (p : Program e) (env : Fin 3 → Jet) : Option Jet :=
  jet env p.code p.result

@[simp] theorem Program.onBox_eq (p : Program e) (env : Fin 3 → Interval) :
    p.onBox env = e.enclose env := interval_eq_expansion env p.code p.result p.correct

@[simp] theorem Program.onJet_eq (p : Program e) (env : Fin 3 → Jet) :
    p.onJet env = e.encloseJet env := jet_eq_expansion env p.code p.result p.correct

def varIndex (br : Branch) (env : Fin 3 → Interval) : Fin 4 :=
  match br with
  | .b0 => if (env 1).hi + (env 2).hi ≤ 2*Interval.scale then 1 else 0
  | .b1 => 2
  | .b2 | .b3 | .b4 => 3

theorem varIndex_eq (br : Branch) (env : Fin 3 → Interval) :
    varianceExpr (varIndex br env) = BranchExpr.chooseVariance br env := by
  cases br with
  | b0 => by_cases h : (env 1).hi+(env 2).hi ≤ 2*Interval.scale <;>
      simp [varIndex, BranchExpr.chooseVariance, h, varianceExpr, u, v]
  | b1 | b2 | b3 | b4 => rfl

def modeIndex (lib : Library) (env : Fin 3 → Interval) : Fin 3 :=
  match lib.A.onBox env, lib.B.onBox env with
  | some a, some b =>
    if 0 ≤ a.lo ∧ 0 ≤ b.lo then 1 else
    if a.hi ≤ 0 ∧ b.hi ≤ 0 then 2 else 0
  | _, _ => 0

theorem modeIndex_eq (lib : Library) (env : Fin 3 → Interval) :
    trapezoidMode (modeIndex lib env) = BranchExpr.chooseMode env endpointA endpointB := by
  simp only [modeIndex, Program.onBox_eq, BranchExpr.chooseMode]
  cases ha : endpointA.enclose env with
  | none => rfl
  | some a =>
    cases hb : endpointB.enclose env with
    | none => rfl
    | some b =>
      by_cases hp : 0 ≤ a.lo ∧ 0 ≤ b.lo
      · simp [hp, trapezoidMode]
      · by_cases hn : a.hi ≤ 0 ∧ b.hi ≤ 0 <;> simp [hp, hn, trapezoidMode]

theorem base_selected (lib : Library) (br : Branch) (env : Fin 3 → Interval) :
    baseExpr (varIndex br env) (modeIndex lib env) = BranchExpr.selectedBase br env := by
  rw [baseExpr, modeIndex_eq, varIndex_eq]
  rfl

def Program.baseUpper (p : Program e) (b : Box) : Option ℤ := do
  let j ← p.onJet (fun i => Jet.coordinate b (indexAxis i))
  let c ← p.onBox (centerVals b)
  return min j.v.hi (centeredUpper b j c.hi)

@[simp] theorem Program.baseUpper_eq (p : Program e) (b : Box) :
    p.baseUpper b = Cube.baseUpper b e := by
  simp only [Program.baseUpper, Cube.baseUpper, Program.onJet_eq, Program.onBox_eq]

def Program.enough (p : Program e) (env : Fin 3 → Interval) (base limit : ℤ) : Bool :=
  match p.onBox env with
  | none => false
  | some a => decide (base-a.lo ≤ limit)

@[simp] theorem Program.enough_eq (p : Program e) (env : Fin 3 → Interval) (base limit : ℤ) :
    p.enough env base limit = enoughSaving env base limit e := by
  unfold Program.enough enoughSaving
  rw [Program.onBox_eq]
  cases e.enclose env <;> rfl

def Library.checkSaving (lib : Library) (env : Fin 3 → Interval) (va : Fin 4)
    (base limit : ℤ) : Bool :=
  if base ≤ limit then true else
  if lib.fallback.enough env base limit then true else
  match lib.cap.onBox env with
  | none => false
  | some cap => decide (∀ i : Fin 6, binStartInt i ≤ cap.hi →
      (lib.gain va i).enough env base limit = true)

set_option maxHeartbeats 0 in
theorem Library.checkSaving_eq (lib : Library) (env : Fin 3 → Interval) (va : Fin 4)
    (base limit : ℤ) :
    lib.checkSaving env va base limit = New35.checkSaving env (varianceExpr va) base limit := by
  unfold Library.checkSaving New35.checkSaving
  rw [Program.enough_eq, Program.onBox_eq]
  by_cases h : base ≤ limit
  · simp only [if_pos h]
  simp only [if_neg h]
  by_cases hs : enoughSaving env base limit (Gain.fallbackE z u v) = true
  · simp only [if_pos hs]
  simp only [if_neg hs]
  cases hc : (Gain.varianceCapE u).enclose env with
  | none => rfl
  | some cap =>
    change decide (∀ i : Fin 6, binStartInt i ≤ cap.hi → (lib.gain va i).enough env base limit = true) =
      decide (∀ i : Fin 6, binStartInt i ≤ cap.hi → enoughSaving env base limit (gainExpr va i) = true)
    apply decide_eq_decide.mpr
    constructor
    · intro h i hi
      exact (Program.enough_eq (lib.gain va i) env base limit) ▸ h i hi
    · intro h i hi
      rw [Program.enough_eq]
      exact h i hi

def Library.check (lib : Library) (br : Branch) (b : Box) (limit : ℤ) : Bool :=
  let env := boxVals b
  let va := varIndex br env
  let m := modeIndex lib env
  match (lib.base va m).baseUpper b with
  | none => false
  | some base => lib.checkSaving env va base limit

set_option maxHeartbeats 0 in
theorem Library.check_eq (lib : Library) (br : Branch) (b : Box) (limit : ℤ) :
    lib.check br b limit = checkObjective br b limit := by
  unfold Library.check checkObjective
  dsimp only
  rw [Program.baseUpper_eq, base_selected]
  cases h : baseUpper b (BranchExpr.selectedBase br (boxVals b)) with
  | none => rfl
  | some base =>
    change lib.checkSaving (boxVals b) (varIndex br (boxVals b)) base limit = _
    rw [Library.checkSaving_eq, varIndex_eq]

end Feedback.Cube.New35.DAG
