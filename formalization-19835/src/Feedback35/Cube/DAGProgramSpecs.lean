import Feedback.Cube.DAGProgramSpecs
import Feedback35.Cube.BranchExpr
import Feedback35.Cube.GainExpr

namespace Feedback.Cube.New35.DAG

abbrev Program := Feedback.Cube.DAG.Program
namespace Programs

abbrev z : Expr (Fin 3) := .var 0
abbrev u : Expr (Fin 3) := .var 1
abbrev v : Expr (Fin 3) := .var 2
abbrev f := Elementary.gateE z
abbrev endpointA := HeadTail.endpointA f u v
abbrev endpointB := HeadTail.endpointB f u v

def varianceExpr : Fin 4 → Expr (Fin 3)
  | 0 => BranchExpr.lowVariance
  | 1 => .minimum BranchExpr.lowVariance (Elementary.smallVarianceE u v)
  | 2 => BranchExpr.transitionVariance
  | _ => BranchExpr.highVariance

def trapezoidMode : Fin 3 → HeadTail.TrapezoidMode
  | 0 => .full
  | 1 => .nonnegative
  | _ => .nonpositive

def baseExpr (va : Fin 4) (tr : Fin 3) : Expr (Fin 3) :=
  Elementary.baseE z u v (HeadTail.withTrapezoid f u v ((trapezoidMode tr).term endpointA endpointB))
    (varianceExpr va)

def gainExpr (va : Fin 4) (i : Fin 6) : Expr (Fin 3) :=
  Gain.binGainE z u v (varianceExpr va) i

end Programs
end Feedback.Cube.New35.DAG
