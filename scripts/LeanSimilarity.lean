/-
Advisory search over built Lean declarations. See scripts/lean-similarity.md.
No proof terms, source text or corpus links enter the ranking.
-/
import Lean

open Lean Meta

namespace Similarity

/-- Two scales of structure. Small fragments survive inserted parameters.
Whole subtrees preserve argument order and de Bruijn binding, even under
renaming. Hashes only rank suggestions. -/
structure Bag where
  counts : Std.HashMap UInt64 Nat := {}
  size : Nat := 0
  deriving Inhabited

def Bag.add (b : Bag) (key : UInt64) : Bag :=
  { counts := b.counts.insert key (b.counts.getD key 0 + 1), size := b.size + 1 }

partial def fingerprint (e : Expr) : StateM Bag (UInt64 × UInt64) := do
  let node (tag : UInt64) (children : Array Expr) : StateM Bag (UInt64 × UInt64) := do
    let mut fragment := tag
    let mut subtree := tag
    for child in children do
      let (kind, tree) ← fingerprint child
      fragment := mixHash fragment kind
      subtree := mixHash subtree tree
    modify fun b => (b.add (mixHash 0 fragment)).add (mixHash 1 subtree)
    return (tag, subtree)
  match e with
  | .mdata _ b => fingerprint b
  | .bvar i => return (2, mixHash 2 (hash i))
  | .const .. => return (3, 3)
  | .sort u => return if u.isZero then (4, 4) else (5, 5)
  | .app f x => node 6 #[f, x]
  | .forallE _ d b bi => node (mixHash 7 (hash bi)) #[d, b]
  | .lam _ d b bi => node (mixHash 8 (hash bi)) #[d, b]
  | .letE _ d v b _ => node 9 #[d, v, b]
  | .proj _ i v => node (mixHash 10 (hash i)) #[v]
  | .lit l => return (11, mixHash 11 (hash l))
  | _ => return (12, 12)

def shape (e : Expr) : Bag :=
  let ((_, tree), bag) := (fingerprint e).run {}
  bag.add (mixHash 13 tree)

def dice (a b : Bag) : Float := Id.run do
  let mut common := 0
  for (h, count) in b.counts do
    common := common + min count (a.counts.getD h 0)
  return (2 * common).toFloat / (a.size + b.size).toFloat

/-- For a predicate, the signature alone often says only 'Prop'. Inspect
its stored lambda, whose binder domains carry the parameter types too. -/
def expression (c : ConstantInfo) : Expr :=
  match c with
  | .defnInfo d => if d.type.getForallBody.isProp then d.value else d.type
  | _ => c.type

/-- Imports precede importers in Lean's module table. A forward pass
finds every module whose use would introduce an import cycle. -/
def dependents (env : Environment) (origin : Name) : NameSet := Id.run do
  let mut excluded : NameSet := {origin}
  for i in [:env.header.modules.size] do
    if env.header.moduleData[i]!.imports.any (fun imp => excluded.contains imp.module) then
      excluded := excluded.insert env.header.modules[i]!.module
  return excluded

/-- Only candidates in the scope module and its same-package imports.
A separately imported draft contributes no candidates. -/
def candidates (env : Environment) (scope query compared : Name)
    (excluded : NameSet) : Array ConstantInfo := Id.run do
  let mut needed : NameSet := {scope}
  let mut result := #[]
  for i in [:env.header.modules.size] do
    let idx := env.header.modules.size - 1 - i
    let mod := env.header.modules[idx]!.module
    if !needed.contains mod then continue
    let data := env.header.moduleData[idx]!
    for imp in data.imports do
      needed := needed.insert imp.module
    -- An excluded importer can still lead to eligible sibling modules.
    if mod.getRoot != scope.getRoot || excluded.contains mod then continue
    for c in data.constants do
      if c.name == query || c.name == compared || c.name.isInternal || isPrivateName c.name then continue
      match c with
      | .defnInfo .. | .thmInfo .. | .opaqueInfo .. | .axiomInfo .. | .ctorInfo .. =>
        result := result.push c
      | _ => continue
  return result

/-- Use binary TF-IDF, discounting correlated references. For example, set
membership elaborates to several constants usually seen together. Split one
unit of credit among a declaration's query references, then average the
credit for each reference across the declarations using it. New draft-only
references cannot discriminate candidates and have no weight. -/
def weights (q : Expr) (cs : Array ConstantInfo) : Std.HashMap Name Float := Id.run do
  let wanted := q.getUsedConstantsAsSet
  let mut freq : Std.HashMap Name (Nat × Float) := {}
  for c in cs do
    let refs := (expression c).getUsedConstants.filter wanted.contains
    for n in refs do
      let (count, credit) := freq.getD n (0, 0)
      freq := freq.insert n (count + 1, credit + 1 / refs.size.toFloat)
  let mut ws : Std.HashMap Name Float := {}
  let mut total := 0.0
  for (n, (count, credit)) in freq do
    let idf := Float.log ((cs.size + 1).toFloat / count.toFloat)
    let weight := idf * idf * (credit / count.toFloat)
    ws := ws.insert n weight
    total := total + weight
  return ws.map fun _ w => w / total

structure Match where
  name : Name
  score : Float
  structureScore : Float
  shared : Array Name
  component : String
  deriving Inhabited

def score (q : Bag) (ws : Std.HashMap Name Float) (name : Name) (e : Expr) (component : String) : Match :=
  let s := dice q (shape e)
  let shared := e.getUsedConstants.filter ws.contains
  let coverage := shared.foldl (init := 0.0) fun acc n => acc + ws.getD n 0
  ⟨name, if ws.isEmpty then s else (s + coverage) / 2, s, shared, component⟩

/-- A law can be one member of a larger conjunction. Show the path to
the matched part and still report the entire declaration to the user. -/
partial def parts (q : Bag) (ws : Std.HashMap Name Float) (e : Expr)
    (path : String) (hit : Match) : Match :=
  if e.isAppOfArity ``And 2 then
    let left := parts q ws e.appFn!.appArg! (path ++ "L") hit
    parts q ws e.appArg! (path ++ "R") left
  else if path.isEmpty then hit
  else
    let part := score q ws hit.name e path
    if part.score > hit.score then part else hit

def best (q : Bag) (ws : Std.HashMap Name Float) (c : ConstantInfo) : Match :=
  let e := expression c
  parts q ws e "" (score q ws c.name e "")

def describe (name : Name) : MetaM (List (String × Json)) := do
  let env ← getEnv
  let c ← getConstInfo name
  let some idx := env.getModuleIdxFor? name | throwError "missing module for {name}"
  let mod := env.header.modules[idx.toNat]!.module.toString
  let pos := (← findDeclarationRanges? name).map (·.selectionRange.pos)
  let ty ← withOptions (fun o => (o.setBool `pp.all true).set `pp.maxSteps (1000000 : Nat))
    (ppExpr c.type)
  let mut fields := [("name", toJson name.toString), ("module", toJson mod),
    ("file", toJson (mod.replace "." "/" ++ ".lean")), ("line", toJson (pos.map (·.line))),
    ("column", toJson (pos.map (·.column + 1))), ("type", toJson ty.pretty)]
  if expression c != c.type then
    let body ← withOptions (·.setBool `pp.fullNames true) (ppExpr (expression c))
    fields := fields ++ [("predicate", toJson body.pretty)]
  return fields

def search (scope query : Name) (limit : Nat) (prior : Bool) : MetaM Json := do
  let env ← getEnv
  let some decl := env.find? query | throwError "unknown declaration {query} in imported modules"
  -- Search the statement behind a theorem declared as just a named proposition.
  let statement := match decl, decl.type with
    | .thmInfo _, .const n _ =>
      match env.find? n with
      | some (.defnInfo d) => if d.type.isProp then ConstantInfo.defnInfo d else decl
      | _ => decl
    | _, _ => decl
  let some idx := env.getModuleIdxFor? query | throwError "missing module for {query}"
  let excluded := if prior then dependents env env.header.modules[idx.toNat]!.module else {}
  let cs := candidates env scope query statement.name excluded
  let e := expression statement
  let q := shape e
  let ws := weights e cs
  let hits := (cs.map (best q ws)).qsort fun a b =>
    if a.score == b.score then Name.quickLt a.name b.name else a.score > b.score
  let mut rows := #[]
  for hit in hits do
    if rows.size == limit then break
    -- Auxiliary equations can be public but have no source declaration.
    if (← findDeclarationRanges? hit.name).isNone then continue
    let mut theorems := #[]
    for c in cs do
      if c.isTheorem && c.type.isConstOf hit.name then
        if (← findDeclarationRanges? c.name).isSome then
          theorems := theorems.push (Json.mkObj (← describe c.name))
    rows := rows.push (Json.mkObj ((← describe hit.name) ++ [
      ("direct_theorems", Json.arr theorems), ("score", toJson hit.score),
      ("structure_score", toJson hit.structureScore), ("component", toJson hit.component),
      ("shared_constants", toJson (hit.shared.map toString))]))
  return Json.mkObj [("advisory", toJson true), ("scope", toJson scope.toString), ("prior", toJson prior),
    ("compared", toJson statement.name.toString), ("query", Json.mkObj (← describe query)),
    ("candidates", toJson cs.size), ("matches", toJson rows)]

end Similarity

unsafe def main (args : List String) : IO UInt32 := do
  let usage := "usage: lean --run scripts/LeanSimilarity.lean [--prior] DECL [LIMIT [SCOPE_MODULE [DRAFT_MODULE]]]"
  let prior := args.contains "--prior"
  let args := args.erase "--prior"
  let some decl := args.head? | IO.eprintln usage; return 2
  let some limit := (args[1]?.getD "5").toNat? | IO.eprintln usage; return 2
  if args.length > 4 || limit == 0 || args.contains "--prior" then IO.eprintln usage; return 2
  let scope := (args[2]?.getD "TruthCore").toName
  let mut imports : Array Import := #[{ module := scope }]
  if let some draft := args[3]? then imports := imports.push { module := draft.toName }
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<similarity>", fileMap := default, maxHeartbeats := 0 }
  let (out, _) ← (MetaM.run' (Similarity.search scope decl.toName limit prior)).toIO ctx { env }
  IO.println out.compress
  return 0
