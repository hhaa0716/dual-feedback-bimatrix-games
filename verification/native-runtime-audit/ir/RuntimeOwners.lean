import Lean

open Lean

private def nameWithNumerals (s : String) : Name :=
  (s.splitOn ".").foldl (fun n w =>
    match w.toNat? with
    | some k => .num n k
    | none => .str n w) .anonymous

unsafe def main : List String → IO Unit
  | [file, output] => do
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := `NativeForest.Shape }, { module := `Leaf35FastPass }] {}
    let out ← IO.FS.Handle.mk output .write
    for sym in ← IO.FS.lines file do
      let n := nameWithNumerals sym
      let owner := ((env.getModuleIdxFor? n).orElse (fun _ => env.getModuleIdxFor? sym.toName)).map
        fun i => env.header.modules[i.toNat]!.module
      let path ← match owner with
        | some m => (·.toString) <$> findOLean m
        | none => pure ""
      out.putStrLn (Json.arr #[toJson sym, toJson (owner.map Name.toString), toJson path]).compress
    out.flush
  | _ => throw <| IO.userError "usage: RuntimeOwners.lean symbols.txt owners.jsonl"
