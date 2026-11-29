import Feedback35.Cube.DAGLeafCore
import FastCubeBridge
import Init.Data.Vector.OfFn

namespace Feedback.Cube.New35.FastLeaf
open CubeCover (Branch Box)
open Feedback.Cube.FastBridge (instr packI unpackI packJ unpackJ)

structure Program where
  code : List FastCubeMachine.Instr
  result : Nat

def prepare (p : DAG.Program e) : Program := ⟨p.code.map instr, p.result⟩

def Program.onBox (p : Program) (env : Fin 3 → Interval) : Option Interval :=
  (FastCubeMachine.interval (fun j => packI (env j)) p.code p.result).map unpackI

def Program.onJet (p : Program) (env : Fin 3 → Jet) : Option Jet :=
  (FastCubeMachine.jet (fun j => packJ (env j)) p.code p.result).map unpackJ

@[simp] theorem onBox_prepare (p : DAG.Program e) (env : Fin 3 → Interval) :
    (prepare p).onBox env = p.onBox env := FastBridge.interval_correct _ _ _
@[simp] theorem onJet_prepare (p : DAG.Program e) (env : Fin 3 → Jet) :
    (prepare p).onJet env = p.onJet env := FastBridge.jet_correct _ _ _

/-- The tables preconvert each static instruction stream once. -/
structure Library where
  A : Program
  B : Program
  cap : Program
  fallback : Program
  base : Vector (Vector Program 3) 4
  gain : Vector (Vector Program 6) 4

def cache (lib : DAG.Library) : Library :=
  ⟨prepare lib.A, prepare lib.B, prepare lib.cap, prepare lib.fallback,
    Vector.ofFn fun v => Vector.ofFn fun m => prepare (lib.base v m),
    Vector.ofFn fun v => Vector.ofFn fun i => prepare (lib.gain v i)⟩

def modeIndex (lib : Library) (env : Fin 3 → Interval) : Fin 3 :=
  match lib.A.onBox env, lib.B.onBox env with
  | some a, some b =>
    if 0 ≤ a.lo ∧ 0 ≤ b.lo then 1 else
    if a.hi ≤ 0 ∧ b.hi ≤ 0 then 2 else 0
  | _, _ => 0

@[simp] theorem mode_cache (lib : DAG.Library) (env : Fin 3 → Interval) :
    modeIndex (cache lib) env = DAG.modeIndex lib env := by
  simp only [modeIndex, DAG.modeIndex, cache, onBox_prepare]
  cases lib.A.onBox env <;> cases lib.B.onBox env <;> rfl

def Program.baseUpper (p : Program) (b : Box) : Option Int := do
  let j ← p.onJet (fun i => Jet.coordinate b (indexAxis i))
  let c ← p.onBox (centerVals b)
  return min j.v.hi (centeredUpper b j c.hi)

@[simp] theorem base_prepare (p : DAG.Program e) (b : Box) :
    (prepare p).baseUpper b = p.baseUpper b := by
  simp only [Program.baseUpper, DAG.Program.baseUpper, onJet_prepare, onBox_prepare]

def Program.enough (p : Program) (env : Fin 3 → Interval) (base limit : Int) : Bool :=
  match p.onBox env with
  | none => false
  | some a => decide (base-a.lo ≤ limit)

@[simp] theorem enough_prepare (p : DAG.Program e) (env : Fin 3 → Interval) (base limit : Int) :
    (prepare p).enough env base limit = p.enough env base limit := by
  simp only [Program.enough, DAG.Program.enough, onBox_prepare]
  cases p.onBox env <;> rfl

def Library.checkSaving (lib : Library) (env : Fin 3 → Interval) (va : Fin 4)
    (base limit : Int) : Bool :=
  if base ≤ limit then true else
  if lib.fallback.enough env base limit then true else
  match lib.cap.onBox env with
  | none => false
  | some cap => decide (∀ i : Fin 6, binStartInt i ≤ cap.hi →
      lib.gain[va.val][i.val].enough env base limit = true)

@[simp] theorem saving_cache (lib : DAG.Library) (env : Fin 3 → Interval) (va : Fin 4)
    (base limit : Int) :
    (cache lib).checkSaving env va base limit = lib.checkSaving env va base limit := by
  simp only [Library.checkSaving, DAG.Library.checkSaving, cache, onBox_prepare,
    enough_prepare, Vector.getElem_ofFn]
  cases lib.cap.onBox env <;> rfl

def Library.check (lib : Library) (br : Branch) (b : Box) (limit : Int) : Bool :=
  let env := boxVals b
  let va := DAG.varIndex br env
  let m := modeIndex lib env
  match lib.base[va.val][m.val].baseUpper b with
  | none => false
  | some base => lib.checkSaving env va base limit

theorem check_cache (lib : DAG.Library) (br : Branch) (b : Box) (limit : Int) :
    (cache lib).check br b limit = lib.check br b limit := by
  have h (v : Fin 4) (m : Fin 3) :
      (cache lib).base[v.val][m.val] = prepare (lib.base v m) := by
    simp [cache]
  simp only [Library.check, DAG.Library.check, mode_cache, h, base_prepare, saving_cache]
  cases (lib.base (DAG.varIndex br (boxVals b)) (DAG.modeIndex lib (boxVals b))).baseUpper b <;> rfl
end Feedback.Cube.New35.FastLeaf
