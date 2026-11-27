import OracleCost
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Select imported theorem declarations by their defining module so that changing
the namespace of a result cannot remove it from this audit. -/
run_cmd do
  let env ← getEnv
  let mut declarations : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if ((`Feedback).isPrefixOf modName || (`OracleCost).isPrefixOf modName) then
      for name in data.constNames, info in data.constants do
        declarations := declarations + 1
        if info matches .axiomInfo _ then
          throwError m!"Project module {modName} declared axiom {name}"
  logInfo m!"Checked {declarations} local declaration records for new axioms."
  let publicTheorems := env.constants.map₁.toList.filterMap fun (name, info) => do
    guard (info matches .thmInfo _)
    guard (!name.isInternal && !isPrivateName name)
    let idx ← env.getModuleIdxFor? name
    let modName ← env.header.moduleNames[idx.toNat]?
    guard (((`Feedback).isPrefixOf modName || (`OracleCost).isPrefixOf modName))
    return name
  if publicTheorems.isEmpty then
    throwError "No project theorems found"
  for name in publicTheorems.mergeSort Name.quickLt do
    let axioms ← collectAxioms name
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError m!"{name} uses unapproved axioms: {unexpected}"
    logInfo m!"{name} | {axioms}"
  logInfo m!"Checked {publicTheorems.length} public theorem declarations."
