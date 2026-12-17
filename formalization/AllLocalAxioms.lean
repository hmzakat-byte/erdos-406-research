import Erdos406
import Lean.Util.CollectAxioms

/-!
Run from the formalization directory with `lake env lean AllLocalAxioms.lean`
after a successful build. Walk the union of the dependency graphs used by
every theorem declaration from every project module imported by the root.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Array Name := #[]
  let mut decls : Array Name := #[]
  let mut declarationCount := 0
  for mod in env.header.moduleNames, modData in env.header.moduleData do
    if (`Erdos406).isPrefixOf mod || (`UniformBlocks).isPrefixOf mod then
      modules := modules.push mod
      declarationCount := declarationCount + modData.constNames.size
      for info in modData.constants do
        if let .thmInfo _ := info then
          decls := decls.push info.name
  if modules.isEmpty || decls.isEmpty then
    throwError "empty audit"
  let (_, state) := ((decls.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"unexpected axiom {ax}"
  for mod in modules do
    logInfo m!"module {mod}"
  logInfo m!"Audited all {decls.size} theorem declarations (including generated ones) among {declarationCount} declarations in {modules.size} project modules."
  logInfo m!"Aggregate axioms {state.axioms}"
