import NativeForest.Shape
import Leaf35FastPass

open Feedback Feedback.Cube.New35
open Feedback.CubeCover (Branch Box)

private def integer (s : String) : IO Int :=
  match s.toInt? with
  | some x => pure x
  | none => throw (IO.userError s!"invalid integer: {s}")

private def branch : String → IO Branch
  | "b0" => pure .b0
  | "b1" => pure .b1
  | "b2" => pure .b2
  | "b3" => pure .b3
  | "b4" => pure .b4
  | s => throw (IO.userError s!"invalid branch: {s}")

private def checkLine (output : IO.FS.Stream) (line : String) : IO Unit := do
  let [owner, mode, br, z0, z1, u0, u1, v0, v1, word] := line.splitOn "\t"
    | throw (IO.userError "expected 10 tab-separated fields")
  let b : Box := ⟨⟨← integer z0, ← integer z1⟩, ⟨← integer u0, ← integer u1⟩,
                  ⟨← integer v0, ← integer v1⟩⟩
  let br ← branch br
  let t := Feedback.Cube.NativeForest.shape word
  let started ← IO.monoMsNow
  let ok ← match mode with
    | "fast" => pure (CubeCover.check fastPass br b t)
    | "pass" => pure (CubeCover.check pass br b t)
    | _ => throw (IO.userError s!"unknown evaluator: {mode}")
  let elapsed := (← IO.monoMsNow) - started
  output.putStrLn s!"{owner}\t{mode}\t{ok}\t{elapsed}"
  output.flush
  unless ok do throw (IO.userError s!"predicate returned false for {owner}")

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "supply a TSV produced by direct.py")
  let lines ← IO.FS.lines input
  let out ← IO.getStdout
  for line in lines do checkLine out line
