import KWZ
import Lean.Util.FoldConsts

/-! Diagnostic only. Read checked declaration bodies of the imported local modules. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  for midx in [:modules.size] do
    let modName := modules[midx]!
    if (`KWZ).isPrefixOf modName then
      for c in env.header.moduleData[midx]!.constants do
        if let some info := env.checked.get.find? c.name then
          let mut localRefs : Array String := #[]
          let mut extRefs : Array String := #[]
          for d in info.getUsedConstantsAsSet do
            if c.name != d then
              if let some i := env.getModuleIdxFor? d then
                if (`KWZ).isPrefixOf modules[i]! then
                  localRefs := localRefs.push d.toString
                else if (`Mathlib).isPrefixOf modules[i]! then
                  extRefs := extRefs.push d.toString
          IO.println s!"{modName}\t{c.name}\t{String.intercalate " " localRefs.toList}\t{String.intercalate " " extRefs.toList}"
