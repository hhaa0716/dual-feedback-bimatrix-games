import Feedback.Cube.DAGProgramSpecs

namespace Feedback.Cube.DAG

/-- A balanced static lookup used only to prove the expansion of long programs.
The numeric interpreter continues to use its array of evaluated registers. -/
inductive SyntaxTable where
  | leaf (val : Expr (Fin 3))
  | node (pivot : ℕ) (left right : SyntaxTable)

def SyntaxTable.get : SyntaxTable → ℕ → Option (Expr (Fin 3))
  | .leaf v, _ => some v
  | .node pivot l r, i => if i < pivot then l.get i else r.get i

end Feedback.Cube.DAG
