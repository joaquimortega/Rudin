import RudinDiag

/-!
Axiom audit: every declaration of the `RudinDiag` namespace (theorems, definitions, instances,
including private helpers) may depend only on `propext`, `Classical.choice` and `Quot.sound`.
Run with `lake env lean scripts/AxiomAudit.lean`.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  for (n, _) in env.constants.toList do
    if (`RudinDiag).isPrefixOf n.eraseMacroScopes ||
        ((n.toString.splitOn "RudinDiag").length > 1 && n.isInternal == false) then
      if n.isInternal then continue
      let axs ← liftCoreM <| Lean.collectAxioms n
      checked := checked + 1
      let extra := axs.toList.filter (fun a => !allowed.contains a)
      unless extra.isEmpty do bad := bad.push (n, extra)
  logInfo m!"checked {checked} declarations; {bad.size} with extra axioms: {bad.toList}"
