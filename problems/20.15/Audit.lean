import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Adapted from the kernel replay check for Kourovka 21.98.
Run with `lake env lean --run Audit.lean` after building the library.
The project is loaded once to read its declarations. A second environment
contains only external dependencies before kernel replay.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `Bergman }] {} 0
  let isProject := fun n : Name => Name.isPrefixOf `Bergman n
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut skipped := 0
  for n in full.header.moduleNames, md in full.header.moduleData do
    if isProject n then
      count := count + 1
      for imp in md.imports do
        unless isProject imp.module || deps.any (fun d => d.module == imp.module) do
          deps := deps.push imp
      for ci in md.constants do
        -- Replay logical declarations and skip only Lean's executable helpers.
        if ci.isUnsafe || ci.isPartial then
          if ci.isPartial && !ci.name.toString.endsWith "._unsafe_rec" then
            throw <| IO.userError s!"Unexpected partial declaration: {ci.name}"
          skipped := skipped + 1
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Project axiom: {ci.name}"
        decls := decls.insert ci.name ci
  let base ← importModules deps {} 0
  if base.header.moduleNames.any isProject then
    throw <| IO.userError "Unexpected project module in base environment"
  IO.println s!"Excluded {skipped} compiler helpers from kernel replay."
  let checked ← Environment.replay decls base
  IO.println s!"Kernel replay succeeded for {count} modules ({decls.size} declarations)."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`Bergman.kourovka_20_15, `Bergman.sharp, `Bergman.spectrum,
      `Bergman.realization, `Bergman.triple_realization, `Bergman.triple_spectrum,
      `Bergman.heis27, `Bergman.finite_survivors] do
    unless decls.contains n && (checked.find? n matches some (.thmInfo _)) do
      throw <| IO.userError s!"Missing theorem: {n}"
    let (axs, _) ← (collectAxioms (m := CoreM) n).toIO
      { fileName := "Audit.lean", fileMap := FileMap.ofString "" } { env := checked }
    IO.println s!"{n} uses {axs}"
    unless axs.all (fun a => allowed.contains a) do
      throw <| IO.userError s!"Unexpected axiom in {n}"
