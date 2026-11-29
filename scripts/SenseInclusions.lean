/-
Report which sense declarations are defined from other sense declarations
(#2212; docs/corpus-model.md, "Definitional inclusion between senses").

Usage, after `lake build`:

    lake env lean --run scripts/SenseInclusions.lean <input.json>

`<input.json>` is `{"root_module": "TruthCore", "sense_constants": [...]}`, the
`lean_declaration` of every disambiguation sense. The tool imports the root
module (every library module, not the Challenges) and prints one JSON object
per sense constant, in input order:

- `declaration` and `found` (whether the name is a constant of the
  environment);
- `reaches`: the other sense constants that occur in its value or in the
  values of the project (`TruthCore.`) definitions that value uses, unfolded
  transitively. This is the `reaches` notion of `scripts/BindTypes.lean`
  restricted to sense constants: a sense constant is reported and still
  unfolded, library constants are boundaries, and binder types inside the
  value count (a predicate over a sense type reaches that type). A statement
  whose bound type reaches the constant therefore also reaches everything
  listed here, which is why the corpus links those senses together ("Which
  senses a statement links");
- `modules`: the modules of the constant and of every project definition
  whose value was unfolded, the inputs that fix `reaches`.

A constant that is not a definition (an inductive type, a structure field, an
opaque constant or axiom) reaches nothing. Nothing here says that one sense
implies another: `reaches` is occurrence after unfolding, and a value such as
`¬ B x ∧ C x` reaches `B`. `truth senses inclusions` turns the output into
`corpus/sense-inclusions.json`.
-/
import Lean

open Lean Meta

structure Reach where
  senses : NameSet := {}
  modules : NameSet := {}

def moduleOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

/-- Sense constants and modules reached from the constant `n`, memoized. A
definition cycle contributes what was found before it closed. -/
partial def reachedOf (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach)) (n : Name) :
    MetaM Reach := do
  if let some found := (← memo.get).get? n then return found
  memo.modify (·.insert n {})
  let mut found : Reach := {}
  if senses.contains n then found := { found with senses := found.senses.insert n }
  if "TruthCore.".isPrefixOf n.toString then
    let env ← getEnv
    if let some (.defnInfo d) := env.find? n then
      if let some m := moduleOf env n then
        found := { found with modules := found.modules.insert m }
      for c in d.value.getUsedConstants do
        let inner ← reachedOf senses memo c
        for s in inner.senses do
          found := { found with senses := found.senses.insert s }
        for m in inner.modules do
          found := { found with modules := found.modules.insert m }
  memo.modify (·.insert n found)
  return found

def sortedNames (s : NameSet) : Json :=
  toJson ((s.toArray.map Name.toString).qsort (· < ·))

def describe (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach)) (n : Name) :
    MetaM Json := do
  let env ← getEnv
  let some info := env.find? n
    | return Json.mkObj [("declaration", Json.str n.toString), ("found", Json.bool false)]
  let mut reach : Reach := {}
  if let some m := moduleOf env n then reach := { reach with modules := reach.modules.insert m }
  if let .defnInfo d := info then
    for c in d.value.getUsedConstants do
      let inner ← reachedOf senses memo c
      for s in inner.senses do
        if s != n then reach := { reach with senses := reach.senses.insert s }
      for m in inner.modules do
        reach := { reach with modules := reach.modules.insert m }
  return Json.mkObj [
    ("declaration", Json.str n.toString),
    ("found", Json.bool true),
    ("reaches", sortedNames reach.senses),
    ("modules", sortedNames reach.modules)]

unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: lean --run scripts/SenseInclusions.lean <input.json>"; return 2
  let input ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let root ← IO.ofExcept (input.getObjValAs? String "root_module")
  let names := (← IO.ofExcept (input.getObjValAs? (Array String) "sense_constants")).map String.toName
  let senses : NameSet := names.foldl (fun s n => s.insert n) {}
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName }] {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<sense-inclusions>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env }
  let memo ← IO.mkRef ({} : Std.HashMap Name Reach)
  let (out, _) ← (MetaM.run' (names.mapM fun n => describe senses memo n)).toIO ctx state
  IO.println (Json.arr out).compress
  return 0
