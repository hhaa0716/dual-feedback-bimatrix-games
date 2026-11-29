import FastCubeTrace
import FastCubeValues

namespace Feedback.Cube.FastBridge

private theorem interval_correspondence (env : Fin 3 → Interval) :
    Correspondence packI ((origDAG% intervalMachine) env) (FastCubeMachine.intervalMachine (fun i => packI (env i))) := by
  constructor
  · intro i
    rfl
  · intro a b
    change (if 0 < b then some (Interval.literal a b) else none).map packI =
      (if 0 < b then some (FastCubeMachine.Interval.literal a b) else none)
    by_cases h : 0 < b <;> simp [h]
  · intro o x
    cases x with
    | none => cases o <;> rfl
    | some a =>
      cases o with
      | neg =>
        change some (packI (a.neg)) = some ((packI a).neg)
        simp
      | square =>
        change some (packI (a.square)) = some ((packI a).square)
        simp
      | sqrt =>
        change some (packI (a.sqrt)) = some ((packI a).sqrt)
        simp
      | positive =>
        change some (packI (a.positive)) = some ((packI a).positive)
        simp
  · intro o x y
    cases x with
    | none => cases o <;> rfl
    | some a =>
      cases y with
      | none => cases o <;> rfl
      | some b =>
        cases o with
        | add =>
          change some (packI (a.add b)) = some ((packI a).add (packI b))
          simp
        | sub =>
          change some (packI (a.sub b)) = some ((packI a).sub (packI b))
          simp
        | mul =>
          change some (packI (a.mul b)) = some ((packI a).mul (packI b))
          simp
        | div =>
          change (if 0 < b.lo then some (a.div b) else none).map packI =
            (if 0 < b.lo then some ((packI a).div (packI b)) else none)
          by_cases h : 0 < b.lo <;> simp [h]
        | minimum =>
          change some (packI (a.minimum b)) = some ((packI a).minimum (packI b))
          simp
        | maximum =>
          change some (packI (a.maximum b)) = some ((packI a).maximum (packI b))
          simp

theorem interval_correct (env : Fin 3 → Interval) (code : List DAG.Instr) (i : Nat) :
    (FastCubeMachine.interval (fun i => packI (env i)) (code.map instr) i).map unpackI = DAG.interval env code i := by
  have h := output_map (interval_correspondence env) code i
  change (DAG.interval env code i).map packI = FastCubeMachine.interval (fun i => packI (env i)) (code.map instr) i at h
  rw [← h]
  cases DAG.interval env code i <;> simp

private theorem jet_correspondence (env : Fin 3 → Jet) :
    Correspondence packJ ((origDAG% jetMachine) env) (FastCubeMachine.jetMachine (fun i => packJ (env i))) := by
  constructor
  · intro i
    rfl
  · intro a b
    change (if 0 < b then some (Jet.constant (Interval.literal a b)) else none).map packJ =
      (if 0 < b then some (FastCubeMachine.Jet.constant (FastCubeMachine.Interval.literal a b)) else none)
    by_cases h : 0 < b <;> simp [h]
  · intro o x
    cases x with
    | none => cases o <;> rfl
    | some a =>
      cases o with
      | neg =>
        change some (packJ (Expr.negJet a)) = some ((packJ a).neg)
        simp
      | square =>
        change some (packJ (a.sq)) = some ((packJ a).sq)
        simp
      | sqrt => rfl
      | positive =>
        change some (packJ (a.pos)) = some ((packJ a).pos)
        simp
  · intro o x y
    cases x with
    | none => cases o <;> rfl
    | some a =>
      cases y with
      | none => cases o <;> rfl
      | some b =>
        cases o with
        | add =>
          change some (packJ (a.add b)) = some ((packJ a).add (packJ b))
          simp
        | sub =>
          change some (packJ (a.sub b)) = some ((packJ a).sub (packJ b))
          simp
        | mul =>
          change some (packJ (a.mul b)) = some ((packJ a).mul (packJ b))
          simp
        | div =>
          change (if 0 < b.v.lo then some (a.div b) else none).map packJ =
            (if 0 < b.v.lo then some ((packJ a).div (packJ b)) else none)
          by_cases h : 0 < b.v.lo <;> simp [h]
        | minimum =>
          change some (packJ (a.minimum b)) = some ((packJ a).minimum (packJ b))
          simp
        | maximum =>
          change some (packJ (Expr.maxJet a b)) = some ((packJ a).maximum (packJ b))
          simp

theorem jet_correct (env : Fin 3 → Jet) (code : List DAG.Instr) (i : Nat) :
    (FastCubeMachine.jet (fun i => packJ (env i)) (code.map instr) i).map unpackJ = DAG.jet env code i := by
  have h := output_map (jet_correspondence env) code i
  change (DAG.jet env code i).map packJ = FastCubeMachine.jet (fun i => packJ (env i)) (code.map instr) i at h
  rw [← h]
  cases DAG.jet env code i <;> simp

end Feedback.Cube.FastBridge

#print axioms Feedback.Cube.FastBridge.interval_correct
#print axioms Feedback.Cube.FastBridge.jet_correct
