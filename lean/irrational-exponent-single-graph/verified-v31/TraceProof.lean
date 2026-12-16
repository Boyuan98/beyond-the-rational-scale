import Lean

/- This file is a stand-alone inspection tool. No project proof imports it.
It follows constants in the type and full stored value of each project declaration,
including generated auxiliaries. Upstream constants terminate a displayed edge. -/

open Lean

def home (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def inspectProof (env : Environment) (path : String) (seeds : Array Name) : IO Unit := do
  let f ← IO.FS.Handle.mk path .write
  let mut seen : NameSet := {}
  let mut todo := seeds
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let part := home env n
    unless (`Audit).isPrefixOf part do continue
    let some info := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    let deps := info.getUsedConstantsAsSet.toArray.qsort Name.lt
    let record := Json.mkObj [
      ("name", toJson n.toString),
      ("module", toJson part.toString),
      ("dependencies", toJson (deps.map fun d => d.toString))]
    f.putStrLn record.compress
    todo := todo ++ deps
  f.flush

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected output filename"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Audit.OrdinaryHosts}, {module := `Audit.IrrationalFamily}] {}
  inspectProof env path #[`Turaudit.Result.theorem_1_1, `Turaudit.Result.one_graph,
    `Turaudit.Result.ordinary_hosts, `Turaudit.Result.limit_explicit, `Turaudit.Result.arbitrarily_close]
