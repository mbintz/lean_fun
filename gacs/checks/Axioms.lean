import Gacs

/-!
Axiom check for the `gacs` formalization package. Run with:

    lake env lean checks/Axioms.lean

Fails if any theorem declared under `Gacs` depends on anything beyond the
three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), which
also catches any `sorry` or `native_decide`.
-/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`Gacs).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    unless ci matches .thmInfo _ do continue
    let ax ← collectAxioms n
    let extra := ax.filter fun a => a ∉ [``propext, ``Classical.choice, ``Quot.sound]
    checked := checked + 1
    unless extra.isEmpty do bad := bad.push (n, extra)
  unless bad.isEmpty do
    throwError "theorems with non-standard axioms: {bad}"
  logInfo m!"{checked} theorems checked: standard axioms only"
