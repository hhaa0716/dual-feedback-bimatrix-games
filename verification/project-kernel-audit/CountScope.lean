import Lean

open Lean

/-- Count the declarations of the project and the subset which `Lean.Replay.replay`
    selects for checking under the pinned Lean release. -/
unsafe def main (args : List String) : IO Unit := do
  let [moduleList] := args | throw <| IO.userError "supply one module per line"
  let modules ← IO.FS.lines moduleList
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut duplicates : Nat := 0
  for printedName in modules do
    let path ← findOLean printedName.toName
    let server := OLeanLevel.server.adjustFileName path
    let privatePart := OLeanLevel.private.adjustFileName path
    let mut files := #[path]
    if ← server.pathExists then
      files := files.push server
      if ← privatePart.pathExists then files := files.push privatePart
    let parts ← readModuleDataParts files
    let some (record, _) := parts.back? | throw <| IO.userError s!"no data: {printedName}"
    for name in record.constNames, ci in record.constants do
      if let some other := declarations[name]? then
        match other, ci with
        | .thmInfo v, .thmInfo w =>
          unless v == w do throw <| IO.userError s!"duplicate theorem contents differ: {name}"
          duplicates := duplicates + 1
        | _, _ => throw <| IO.userError s!"unexpected duplicate non-theorem: {name}"
      declarations := declarations.insert name ci
  let mut unsafeCount := 0
  let mut partialCount := 0
  let mut safeCount := 0
  for (_, ci) in declarations do
    if ci.isUnsafe then unsafeCount := unsafeCount + 1
    else if ci.isPartial then partialCount := partialCount + 1
    else safeCount := safeCount + 1
  IO.println <| Json.compress <| Json.mkObj [
    ("modules", toJson modules.size), ("distinct", toJson declarations.size),
    ("duplicates", toJson duplicates), ("checked_by_lean_replay", toJson safeCount),
    ("unsafe", toJson unsafeCount), ("partial", toJson partialCount)]
