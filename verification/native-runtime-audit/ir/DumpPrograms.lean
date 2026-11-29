import Leaf35FastLeaf

open Feedback.Cube.New35

private def dagInstr : Feedback.Cube.DAG.Instr → String
  | .var i => s!"v {i.val}"
  | .const n d => s!"c {n} {d}"
  | .unary op i => s!"u {reprStr op} {i}"
  | .binary op i j => s!"b {reprStr op} {i} {j}"

private def fastInstr : FastCubeMachine.Instr → String
  | .var i => s!"v {i.val}"
  | .const n d => s!"c {n} {d}"
  | .unary op i => s!"u {reprStr op} {i}"
  | .binary op i j => s!"b {reprStr op} {i} {j}"

private def dumpOne (h : IO.FS.Handle) (slot : String) (plain : DAG.Program e) (fast : FastLeaf.Program) : IO Unit := do
  h.putStrLn s!"slot\t{slot}\tcanonical\t{plain.result}\t{plain.code.length}"
  for i in plain.code do h.putStrLn (dagInstr i)
  h.putStrLn s!"slot\t{slot}\taccelerated\t{fast.result}\t{fast.code.length}"
  for i in fast.code do h.putStrLn (fastInstr i)

def main : List String → IO Unit
  | [destination] => do
    let h ← IO.FS.Handle.mk destination .write
    let d := verifiedLibrary
    let f := FastLeaf.verified
    dumpOne h "A" d.A f.A
    dumpOne h "B" d.B f.B
    dumpOne h "cap" d.cap f.cap
    dumpOne h "fallback" d.fallback f.fallback
    for v in List.finRange 4 do
      for m in List.finRange 3 do
        dumpOne h s!"base.{v.val}.{m.val}" (d.base v m) ((f.base.get v).get m)
      for i in List.finRange 6 do
        dumpOne h s!"gain.{v.val}.{i.val}" (d.gain v i) ((f.gain.get v).get i)
    h.flush
  | _ => throw (IO.userError "usage: DumpPrograms.lean output.tsv")
