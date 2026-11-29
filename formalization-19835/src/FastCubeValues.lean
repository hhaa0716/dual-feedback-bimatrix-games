import Feedback.Cube.JetExpr
import FastCubeMachine

/-! The native evaluator uses the same closed integer intervals as the
reference evaluator and stores the three finite-difference coordinates explicitly. -/

namespace Feedback.Cube.FastBridge

def packI (x : Interval) : FastCubeMachine.Interval := ⟨x.lo, x.hi⟩
def unpackI (x : FastCubeMachine.Interval) : Interval := ⟨x.lo, x.hi⟩

@[simp] theorem unpackI_packI (x : Interval) : unpackI (packI x) = x := rfl
@[simp] theorem packI_unpackI (x : FastCubeMachine.Interval) : packI (unpackI x) = x := rfl
@[simp] theorem packI_lo (x : Interval) : (packI x).lo = x.lo := rfl
@[simp] theorem packI_hi (x : Interval) : (packI x).hi = x.hi := rfl

def packJ (x : Jet) : FastCubeMachine.Jet :=
  ⟨packI x.v, packI (x.d .z), packI (x.d .u), packI (x.d .v)⟩

def unpackJ (x : FastCubeMachine.Jet) : Jet :=
  ⟨unpackI x.v, fun i => match i with
    | .z => unpackI x.dz
    | .u => unpackI x.du
    | .v => unpackI x.dv⟩

@[simp] theorem unpackJ_packJ (x : Jet) : unpackJ (packJ x) = x := by
  cases x with
  | mk v d =>
    apply congrArg (Jet.mk v)
    funext i
    cases i <;> rfl

@[simp] theorem packJ_unpackJ (x : FastCubeMachine.Jet) : packJ (unpackJ x) = x := rfl
@[simp] theorem packJ_v (x : Jet) : (packJ x).v = packI x.v := rfl

@[simp] theorem packI_literal (a b : Int) :
    packI (Interval.literal a b) = FastCubeMachine.Interval.literal a b := rfl

@[simp] theorem packI_neg (x : Interval) : packI x.neg = (packI x).neg := rfl
@[simp] theorem packI_positive (x : Interval) : packI x.positive = (packI x).positive := rfl
@[simp] theorem packI_square (x : Interval) : packI x.square = (packI x).square := rfl
@[simp] theorem packI_sqrt (x : Interval) : packI x.sqrt = (packI x).sqrt := rfl

@[simp] theorem packI_add (x y : Interval) : packI (x.add y) = (packI x).add (packI y) := rfl
@[simp] theorem packI_sub (x y : Interval) : packI (x.sub y) = (packI x).sub (packI y) := rfl
@[simp] theorem packI_mul (x y : Interval) : packI (x.mul y) = (packI x).mul (packI y) := rfl
@[simp] theorem packI_div (x y : Interval) : packI (x.div y) = (packI x).div (packI y) := rfl
@[simp] theorem packI_minimum (x y : Interval) :
    packI (x.minimum y) = (packI x).minimum (packI y) := rfl
@[simp] theorem packI_maximum (x y : Interval) :
    packI (x.maximum y) = (packI x).maximum (packI y) := rfl
@[simp] theorem packI_hull (x y : Interval) : packI (x.hull y) = (packI x).hull (packI y) := rfl

@[simp] theorem packJ_constant (x : Interval) :
    packJ (Jet.constant x) = FastCubeMachine.Jet.constant (packI x) := rfl

@[simp] theorem packJ_neg (x : Jet) : packJ (Expr.negJet x) = (packJ x).neg := rfl
@[simp] theorem packJ_sq (x : Jet) : packJ x.sq = (packJ x).sq := rfl
@[simp] theorem packJ_add (x y : Jet) : packJ (x.add y) = (packJ x).add (packJ y) := rfl
@[simp] theorem packJ_sub (x y : Jet) : packJ (x.sub y) = (packJ x).sub (packJ y) := rfl
@[simp] theorem packJ_mul (x y : Jet) : packJ (x.mul y) = (packJ x).mul (packJ y) := rfl
@[simp] theorem packJ_div (x y : Jet) : packJ (x.div y) = (packJ x).div (packJ y) := rfl

@[simp] theorem packJ_pos (x : Jet) : packJ x.pos = (packJ x).pos := by
  by_cases ha : 0 ≤ x.v.lo
  · simp only [Jet.pos, FastCubeMachine.Jet.pos, packJ_v, packI_lo, ha, if_true]
  · by_cases hb : x.v.hi ≤ 0 <;>
      simp only [Jet.pos, FastCubeMachine.Jet.pos, packJ_v, packI_lo, packI_hi,
        ha, hb, if_true, if_false] <;> rfl

@[simp] theorem packJ_minimum (x y : Jet) :
    packJ (x.minimum y) = (packJ x).minimum (packJ y) := by
  by_cases ha : x.v.hi ≤ y.v.lo
  · simp only [Jet.minimum, FastCubeMachine.Jet.minimum, packJ_v, packI_hi, packI_lo, ha, if_true]
  · by_cases hb : y.v.hi ≤ x.v.lo <;>
      simp only [Jet.minimum, FastCubeMachine.Jet.minimum, packJ_v, packI_hi, packI_lo,
        ha, hb, if_true, if_false]; rfl

@[simp] theorem packJ_maximum (x y : Jet) :
    packJ (Expr.maxJet x y) = (packJ x).maximum (packJ y) := by
  simp only [Expr.maxJet, FastCubeMachine.Jet.maximum, packJ_neg, packJ_minimum]

end Feedback.Cube.FastBridge
