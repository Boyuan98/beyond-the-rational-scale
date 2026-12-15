import Lean.Replay

/-!
Replay all checked local constants on top of the pinned imported dependencies.
This diagnostic does not import KWZ into its own elaboration environment.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let target ← match args with
    | [] => pure `KWZ
    | ["minimum"] => pure `KWZ.Threshold
    | _ => throw <| IO.userError "expected no arguments, or 'minimum'"
  let orig ← importModules #[{ module := target }] {} 0
  let mut deps : Array Import := #[]
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut moduleCount := 0
  let mut theoremCount := 0
  for i in [:orig.header.moduleNames.size] do
    let modName := orig.header.moduleNames[i]!
    if (`KWZ).isPrefixOf modName then
      moduleCount := moduleCount + 1
      let sectionData := orig.header.moduleData[i]!
      for imp in sectionData.imports do
        if !(`KWZ).isPrefixOf imp.module && !(deps.any (fun j => j.module == imp.module)) then
          deps := deps.push imp
      for c in sectionData.constants do
        let some info := orig.checked.get.find? c.name
          | throw <| IO.userError s!"missing local declaration {c.name}"
        if info.isUnsafe || info.isPartial then
          throw <| IO.userError s!"unsafe or partial declaration: {info.name}"
        match info with
        | .axiomInfo _ => throw <| IO.userError s!"local axiom: {info.name}"
        | .thmInfo _ => theoremCount := theoremCount + 1
        | _ => pure ()
        batch := batch.insert info.name info
  if batch.isEmpty then throw <| IO.userError "no project declarations"
  IO.println s!"{target} ({moduleCount} modules). Rechecking {batch.size} constants, including {theoremCount} theorems."
  let base ← importModules deps {} 0
  if base.header.moduleNames.any ((`KWZ).isPrefixOf ·) then
    throw <| IO.userError "a local module was present in the base environment"
  for (n, _) in batch do
    if base.contains n then throw <| IO.userError s!"local name already present: {n}"
  IO.println s!"Base: {base.header.moduleNames.size} imported modules. No project definitions present."
  -- Lean uses normalized (unqualified) private names inside each module.
  -- Replay one module at a time, preserving the entire checked kernel environment.
  let mut done := base
  for i in [:orig.header.moduleNames.size] do
    let modName := orig.header.moduleNames[i]!
    if (`KWZ).isPrefixOf modName then
      let mut block : Std.HashMap Name ConstantInfo := {}
      for c in orig.header.moduleData[i]!.constants do
        block := block.insert c.name batch[c.name]!
      let next ← Lean.Environment.replay block done
      done := Lean.Environment.ofKernelEnv next.toKernelEnv
  for (n,_) in batch do
    if (done.checked.get.find? n).isNone then throw <| IO.userError s!"local name missing after replay: {n}"
  IO.println s!"KERNEL REPLAY OK {batch.size}"
