import TriangularGinzburg
import Lean

/-! Check trust dependencies of every project declaration. The wrapper imports
all mathematics modules first. This is not an audit of statement meaning. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      let moduleName := env.header.moduleNames[idx]!
      if (`TriangularGinzburg).isPrefixOf moduleName then acc.push name else acc
  if names.isEmpty then
    throwError "Axiom audit found no project declarations; check the imports."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unapproved transitive axiom {ax} in project declaration {name}"
  logInfo m!"Axiom audit: {names.size} project declarations checked. This is not a completeness or semantic audit."
