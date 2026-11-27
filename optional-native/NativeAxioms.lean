import NativeForest
import Lean.Util.CollectAxioms

open Lean Meta Elab Command

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- For each native decision: declaration, owning module, checked projection, role.
private def witnesses : Array (Name × Name × Name × String) := #[
  (`Feedback.Cube.NativeForest.p000, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p001, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p002, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p003, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p004, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p005, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p006, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p007, `NativeForest.Group00, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p008, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p009, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p010, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p011, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p012, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p013, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p014, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p015, `NativeForest.Group01, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p016, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p017, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p018, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p019, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p020, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p021, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p022, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p023, `NativeForest.Group02, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p024, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p025, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p026, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p027, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p028, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p029, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p030, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p031, `NativeForest.Group03, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p032, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p033, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p034, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p035, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p036, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p037, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p038, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p039, `NativeForest.Group04, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p040, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p041, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p042, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p043, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p044, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p045, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p046, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p047, `NativeForest.Group05, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p048, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p049, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p050, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p051, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p052, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p053, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p054, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p055, `NativeForest.Group06, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p056, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p057, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p058, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p059, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p060, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p061, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p062, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p063, `NativeForest.Group07, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p064, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p065, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p066, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p067, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p068, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p069, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p070, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p071, `NativeForest.Group08, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p072, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p073, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p074, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p075, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p076, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p077, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p078, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p079, `NativeForest.Group09, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p080, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p081, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p082, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p083, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p084, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p085, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p086, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p087, `NativeForest.Group10, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p088, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p089, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p090, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p091, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p092, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p093, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p094, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p095, `NativeForest.Group11, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p096, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p097, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p098, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p099, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p100, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p101, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p102, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p103, `NativeForest.Group12, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p104, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p105, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p106, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p107, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p108, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p109, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p110, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p111, `NativeForest.Group13, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p112, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p113, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p114, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p115, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p116, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p117, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p118, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p119, `NativeForest.Group14, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p120, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p121, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p122, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p123, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p124, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p125, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p126, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p127, `NativeForest.Group15, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p128, `NativeForest.Group16, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p129, `NativeForest.Group16, `Feedback.Cube.NativeForest.Piece.ok, "piece"),
  (`Feedback.Cube.NativeForest.p130, `NativeForest.Group16, `Feedback.Cube.NativeForest.Piece.ok, "piece")
]

private def owner? (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

run_cmd do
  let env := (← getEnv).setExporting false
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut native := #[]
  for (piece, mod, proj, role) in witnesses do
    unless owner? env piece == some mod do
      throwError m!"wrong owner for {piece}"
    let axs ← collectAxioms piece
    let own := axs.filter fun n => !standard.contains n && owner? env n == some mod
    let #[ax] := own | throwError m!"expected one native evaluation from {mod} for {piece}, got {own}"
    unless owner? env ax == some mod && !native.contains ax do
      throwError m!"unexpected owner or reused native evaluation: {piece}, {ax}"
    let userName := privateToUserName ax
    unless userName.toString.contains "._native.native_decide.ax" do
      throwError m!"unexpected native declaration name: {ax}"
    let some (.axiomInfo info) := env.find? ax | throwError m!"could not read axiom {ax}"
    let #[α, lhs, rhs] := info.type.getAppArgs | throwError m!"unexpected axiom type: {ax}"
    unless info.type.isAppOf ``Eq && α.isConstOf ``Bool && rhs.isConstOf ``Bool.true &&
        lhs.isAppOfArity ``Decidable.decide 2 do
      throwError m!"expected a native decision of a closed Boolean equality: {ax}"
    let some fld := env.getProjectionFnInfo? proj | throwError m!"missing field {proj}"
    let some (.defnInfo obj) := env.find? piece | throwError m!"missing definition {piece}"
    let ctor := obj.value.consumeMData
    unless ctor.isAppOf fld.ctorName do
      throwError m!"expected a constructor for {piece}, got {ctor.getAppFn}"
    let some proof := ctor.getAppArgs[fld.numParams + fld.i]? | throwError m!"missing {proj} in {piece}"
    liftTermElabM do
      let expected ← inferType proof
      let claim := lhs.getAppArgs[0]!
      unless claim == expected || (← withReducible <| isDefEq claim expected) do
        throwError m!"native assertion does not establish {proj} of {piece}: {ax}"
    native := native.push ax
    logInfo m!"{role} {piece} | {ax}"
  let mut previous : Option (Array Name) := none
  for (goal, mod) in #[(`Feedback.Cube.NativeForest.full_cube, `NativeForest.Full), (`Feedback.NativeGame.game_guarantee, `NativeForest.GameGuarantee), (`Feedback.NativeGame.approximate_game_guarantee, `NativeForest.ApproximateGameGuarantee)] do
    unless owner? env goal == some mod do
      throwError m!"unexpected owner of public goal {goal}"
    let all ← collectAxioms goal
    let extra := all.filter fun n => !standard.contains n
    unless extra.all native.contains do
      throwError m!"uncounted native evaluations in {goal}: {extra}"
    if let some prior := previous then
      unless prior.size == extra.size && prior.all extra.contains do
        throwError m!"the public goals use different native assumptions: {goal}"
    previous := some extra
    logInfo m!"goal {goal} | {mod} | native {extra.size} | standard {all.filter standard.contains}"
    for ax in all.filter standard.contains do
      logInfo m!"goal-standard {goal} | {ax}"
    for ax in extra do
      logInfo m!"goal-assertion {goal} | {ax}"
  for (n, info) in env.constants.map₁.toList do
    if info matches .axiomInfo _ then
      if let some mod := owner? env n then
        if (`NativeForest).isPrefixOf mod && !native.contains n then
          throwError m!"unexpected optional-package axiom {n} in {mod}"
  logInfo m!"native-evaluations {native.size}"
#check @Feedback.Cube.NativeForest.full_cube
#print axioms Feedback.Cube.NativeForest.full_cube
#check @Feedback.NativeGame.game_guarantee
#print axioms Feedback.NativeGame.game_guarantee
#check @Feedback.NativeGame.approximate_game_guarantee
#print axioms Feedback.NativeGame.approximate_game_guarantee
