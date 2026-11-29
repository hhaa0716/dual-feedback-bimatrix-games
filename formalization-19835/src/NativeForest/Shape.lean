import Feedback.Cube.Cover

namespace Feedback.Cube.NativeForest
open CubeCover (Axis Trace)
private def pushToken (stack : List (Trace Unit)) (token : Char) : List (Trace Unit) :=
  if token == 'L' then Trace.leaf () :: stack
  else match stack with
    | r :: l :: rest =>
      let a := if token == 'z' then Axis.z else if token == 'u' then Axis.u else Axis.v
      Trace.split a l r :: rest
    | _ => []

/-- Postorder string over L,z,u,v. Any resulting tree is a closed cover
of the supplied box; an empty stack falls back to a single root leaf. -/
def shape (s : String) : Trace Unit :=
  ((s.toList.foldl pushToken []).head?).getD (.leaf ())

end Feedback.Cube.NativeForest
