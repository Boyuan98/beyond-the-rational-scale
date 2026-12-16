import Lake.Check.Compare
import Lake.Check.Axioms
import Lean

/- Compare a proof export with an independently elaborated file of propositions.
   Neither export is imported into this program's environment.
   This checks the meaning of the statement and the axiom allowlist.
   Nanoda and Lean's kernel separately type-check the proof terms. -/
open Lean LeanExport

def roots : Array (Name × Name) := #[
  (`Turaudit.Result.GoalMain, `Turaudit.Result.theorem_1_1),
  (`Turaudit.Result.GoalOne, `Turaudit.Result.one_graph),
  (`Turaudit.Result.GoalHosts, `Turaudit.Result.ordinary_hosts),
  (`Turaudit.Result.GoalLimit, `Turaudit.Result.limit_explicit),
  (`Turaudit.Result.GoalFamily, `Turaudit.Result.arbitrarily_close),
  (`Turaudit.Result.GoalRatios, `Turaudit.Result.same_graph_limits)]

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def check (ref proof : ExportedEnv) : IO Unit := do
  IO.println s!"Parsed {ref.constMap.size} reference constants and {proof.constMap.size} proof constants."
  for e in [ref, proof] do
    unless e.constOrder.size == e.constMap.size do
      throw <| IO.userError "duplicate declaration"
  let mut starts := allowed
  for (d,t) in roots do
    let some (.defnInfo g) := ref.constMap[d]? |
      throw <| IO.userError s!"missing proposition {d}"
    let some (.thmInfo p) := proof.constMap[t]? |
      throw <| IO.userError s!"missing theorem {t}"
    unless g.levelParams.isEmpty && p.levelParams.isEmpty do
      throw <| IO.userError s!"expected a closed, monomorphic proposition for {t}"
    -- The reference is an identity function with the target proposition as
    -- domain. Check the whole type *and* the value without substitutions.
    let expectedType := mkForall `h .default p.type p.type
    let expectedValue := mkLambda `h .default p.type (mkBVar 0)
    unless g.type == expectedType && g.value == expectedValue do
      throw <| IO.userError s!"statement mismatch for {t}"
    starts := starts ++ p.type.getUsedConstants
    IO.println s!"Matched the statement of {t}."
  -- Compare the entire transitive closure of the statement constants and
  -- the three axioms. Neither the theorem-hole nor definition-hole list
  -- in Lake.Check.compareAt gets any entries.
  match Lake.Check.compareAt ref proof #[] #[] starts with
  | .error msg => throw <| IO.userError msg
  | .ok _ => IO.println "Compared all statement dependencies and all three axiom signatures with Lake.Check.compareAt."
  for n in proof.constOrder do
    if let some (.axiomInfo ..) := proof.constMap[n]? then
      unless allowed.contains n do throw <| IO.userError s!"unexpected axiom: {n}"
  match Lake.Check.checkAxioms proof (roots.map Prod.snd) #[] allowed with
  | .error msg => throw <| IO.userError msg
  | .ok _ => IO.println "Lake.Check.checkAxioms accepted all six theorem roots with only propext, Classical.choice and Quot.sound."

def readExport (path : String) : IO ExportedEnv :=
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

def main (args : List String) : IO Unit := do
  let [reference,solution] := args |
    throw <| IO.userError "Usage: lean --run Compare.lean reference.jsonl certificate.jsonl"
  let r ← readExport reference
  let p ← readExport solution
  check r p
