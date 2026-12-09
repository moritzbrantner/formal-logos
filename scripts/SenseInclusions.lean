/-
Report which sense declarations are defined from other sense declarations,
and which senses the declarations of statements actually use (#2212;
docs/corpus-model.md, "Definitional inclusion between senses").

Usage, after `lake build`:

    lake env lean --run scripts/SenseInclusions.lean <input.json>

`<input.json>` is `{"root_module": "TruthCore", "sense_constants": [...],
"records": [...]}`: the `lean_declaration` of every disambiguation sense, and
the `lean_declaration` of every statement whose senses the checker may read
against an inclusion. The tool imports the root module (every library module,
not the Challenges) and prints one JSON array:

- one object per sense constant, in input order: `declaration`, `found`,
  `reaches` (the other sense constants that occur in its value or in the
  values of the project (`TruthCore.`) definitions that value uses, unfolded
  transitively: the `reaches` notion of `scripts/BindTypes.lean` restricted
  to sense constants; a sense constant is reported and still unfolded, library
  constants are boundaries, binder types inside a value count) and `unfolded`
  (the project definitions whose values were read, itself included);
- one object per record declaration: `record`, `found`, `direct` (the sense
  constants its type reaches when unfolding stops at every sense constant: the
  senses it states, as `bind-check`'s sense check reads them), `positive` (the
  same, skipping every negative position: the argument of `¬` and the
  antecedent of a non-dependent `→`), `binders` (the explicit binders of its
  type whose type ends in `Prop`: free predicate parameters, which the
  used-sense rule reads as unknown unless tagged) and `unfolded`. A definition is read
  through its value, any other constant through its type;
- one object per `neutral` input entry `{"declaration", "parameter",
  "theorems"}` (a `neutral_parameters` marker and the result theorems whose
  arguments list a statement with that declaration, #2380):
  `neutral_declaration`, `parameter`, `index` (the binder's argument index in
  the declaration's type telescope, implicit binders included), `own` (the
  sense constants the declaration's own type reaches: the full reach of what
  `describeRecord` reads), `theorems` (per theorem, `found` and `fillings`:
  every application of the declaration in the theorem's type, binder types
  and conclusion, read syntactically under binders with nothing unfolded,
  gives the argument in the binder's position, metadata stripped and
  eta-reduced: `{"filler": text, "variable": true}` when it is a binder of
  the theorem itself, otherwise `{"filler": text, "reaches": [...]}` with the
  sense constants its constants reach (unfolded as for `reaches` above);
  `{"partial": true}` when the declaration is applied to too few arguments or
  occurs unapplied, so the filler is not visible) and `unfolded` (the
  declaration, the theorems and the definitions read). `blocked` replaces
  them when the declaration is unknown or has no binder of that name;
- one final object `{"spans":{name: {"module", "start", "end"}}}`: the source
  lines of every declaration listed under `unfolded` that has a declaration
  range. `truth senses inclusions` hashes their text into the entries'
  identities, so an edit elsewhere in a module stales nothing.

Nothing here says that one sense implies another: `reaches` is occurrence after
unfolding, and a value such as `¬ B x ∧ C x` reaches `B`.
-/
import Lean

open Lean Meta

structure Reach where
  senses : NameSet := {}
  unfolded : NameSet := {}

def Reach.union (a b : Reach) : Reach :=
  { senses := b.senses.foldl (·.insert ·) a.senses,
    unfolded := b.unfolded.foldl (·.insert ·) a.unfolded }

def isProject (n : Name) : Bool := "TruthCore.".isPrefixOf n.toString

/-- Full reach of the constant `n` (sense constants still unfolded), memoized.
A definition cycle contributes what was found before it closed. -/
partial def fullReach (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach)) (n : Name) :
    MetaM Reach := do
  if let some found := (← memo.get).get? n then return found
  memo.modify (·.insert n {})
  let mut found : Reach := {}
  if senses.contains n then found := { found with senses := found.senses.insert n }
  if isProject n then
    if let some (.defnInfo d) := (← getEnv).find? n then
      found := { found with unfolded := found.unfolded.insert n }
      for c in d.value.getUsedConstants do
        found := found.union (← fullReach senses memo c)
  memo.modify (·.insert n found)
  return found

mutual
/-- Reach of an expression that stops at sense constants. With `positive`,
negative positions (the argument of `Not`, the antecedent of a non-dependent
arrow) are skipped. `memo` caches the reach of a project definition. -/
partial def stopReach (senses : NameSet) (positive : Bool) (memo : IO.Ref (Std.HashMap Name Reach))
    (e : Expr) : MetaM Reach := do
  match e.consumeMData with
  | .const n _ => constReach senses positive memo n
  | .app f a =>
    if positive && f.consumeMData.isConstOf ``Not then return {}
    return (← stopReach senses positive memo f).union (← stopReach senses positive memo a)
  | .lam _ d b _ =>
    return (← stopReach senses positive memo d).union (← stopReach senses positive memo b)
  | .forallE _ d b _ =>
    let body ← stopReach senses positive memo b
    if positive && !b.hasLooseBVar 0 then return body
    return (← stopReach senses positive memo d).union body
  | .letE _ t v b _ =>
    return ((← stopReach senses positive memo t).union (← stopReach senses positive memo v)).union
      (← stopReach senses positive memo b)
  | .proj _ _ s => stopReach senses positive memo s
  | _ => return {}

/-- The stopping reach of a constant in a position `stopReach` reads. -/
partial def constReach (senses : NameSet) (positive : Bool)
    (memo : IO.Ref (Std.HashMap Name Reach)) (n : Name) : MetaM Reach := do
  if senses.contains n then return { senses := ({} : NameSet).insert n }
  if !isProject n then return {}
  if let some found := (← memo.get).get? n then return found
  memo.modify (·.insert n {})
  let mut found : Reach := {}
  if let some (.defnInfo d) := (← getEnv).find? n then
    let inner ← stopReach senses positive memo d.value
    found := { inner with unfolded := inner.unfolded.insert n }
  memo.modify (·.insert n found)
  return found
end

def sortedNames (s : NameSet) : Json :=
  toJson ((s.toArray.map Name.toString).qsort (· < ·))

def describeSense (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach)) (n : Name) :
    MetaM (Json × NameSet) := do
  let some info := (← getEnv).find? n
    | return (Json.mkObj [("declaration", Json.str n.toString), ("found", Json.bool false)], {})
  let mut reach : Reach := {}
  if let .defnInfo d := info then
    reach := { reach with unfolded := reach.unfolded.insert n }
    for c in d.value.getUsedConstants do
      reach := reach.union (← fullReach senses memo c)
  let others := reach.senses.foldl (fun s m => if m == n then s else s.insert m) ({} : NameSet)
  return (Json.mkObj [
    ("declaration", Json.str n.toString),
    ("found", Json.bool true),
    ("reaches", sortedNames others),
    ("unfolded", sortedNames reach.unfolded)], reach.unfolded)

/-- The explicit binders of `n`'s type whose own type ends in `Prop`
(`Prop`, `α → Prop`, `α → β → Prop`, …): the free predicate parameters a
statement may formalize a sense through. Read after `whnf` of the binder
type's result, so an abbreviation for `… → Prop` counts. -/
def propBinders (n : Name) : MetaM (Array String) := do
  let some info := (← getEnv).find? n | return #[]
  forallTelescopeReducing info.type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isExplicit do continue
      let endsInProp ← forallTelescopeReducing d.type fun _ b => return (← whnf b).isProp
      if endsInProp then out := out.push d.userName.toString
    return out

def describeRecord (senses : NameSet) (direct positive : IO.Ref (Std.HashMap Name Reach))
    (n : Name) : MetaM (Json × NameSet) := do
  let some info := (← getEnv).find? n
    | return (Json.mkObj [("record", Json.str n.toString), ("found", Json.bool false)], {})
  -- A statement whose declaration is itself a sense constant states that sense.
  let body := if senses.contains n then Expr.const n [] else match info with
    | .defnInfo d => d.value
    | _ => info.type
  let d ← stopReach senses false direct body
  let p ← stopReach senses true positive body
  let unfolded := (d.unfolded.foldl (·.insert ·) p.unfolded).insert n
  return (Json.mkObj [
    ("record", Json.str n.toString),
    ("found", Json.bool true),
    ("direct", sortedNames d.senses),
    ("positive", sortedNames p.senses),
    ("binders", toJson (← propBinders n)),
    ("unfolded", sortedNames unfolded)], unfolded)

/-- The sense constants and project definitions the constants of `e` reach
(`fullReach` of each). -/
def exprReach (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach)) (e : Expr) :
    MetaM Reach := do
  let mut reach : Reach := {}
  for c in e.getUsedConstants do
    reach := reach.union (← fullReach senses memo c)
  return reach

/-- One filling of the binder at argument index `i` of `d`, found in a theorem
whose own binders are `xs` (see the module docstring). -/
def fillingJson (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach)) (xs : Array Expr)
    (filler : Option Expr) : MetaM (Json × NameSet) := do
  let some a := filler
    | return (Json.mkObj [("partial", Json.bool true)], {})
  let a := a.consumeMData.eta
  let text := toString (← ppExpr a)
  if a.isFVar && xs.contains a then
    return (Json.mkObj [("filler", Json.str text), ("variable", Json.bool true)], {})
  let reach ← exprReach senses memo a
  return (Json.mkObj [("filler", Json.str text), ("reaches", sortedNames reach.senses)],
    reach.unfolded)

/-- Every filling of the binder at argument index `i` of `d` in `e`, read
syntactically under binders (nothing unfolded); an application of `d` to at
most `i` arguments, or `d` unapplied, is a partial filling. -/
partial def fillingsIn (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach))
    (xs : Array Expr) (d : Name) (i : Nat) (e : Expr) : MetaM (Array Json × NameSet) := do
  let go := fillingsIn senses memo xs d i
  let both := fun (a b : Array Json × NameSet) => (a.1 ++ b.1, b.2.foldl (·.insert ·) a.2)
  match e.consumeMData with
  | .app .. =>
    let e := e.consumeMData
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    let mut acc : Array Json × NameSet := (#[], {})
    if f.isConstOf d then
      let (j, u) ← fillingJson senses memo xs args[i]?
      acc := (#[j], u)
    else
      acc := both acc (← go f)
    for a in args do
      acc := both acc (← go a)
    return acc
  | .const n _ =>
    if n == d then return (#[Json.mkObj [("partial", Json.bool true)]], {}) else return (#[], {})
  | .lam n t b bi | .forallE n t b bi =>
    let inner ← go t
    withLocalDecl n bi t fun x => do return both inner (← go (b.instantiate1 x))
  | .letE n t v b _ =>
    let inner := both (← go t) (← go v)
    withLetDecl n t v fun x => do return both inner (← go (b.instantiate1 x))
  | .proj _ _ s => go s
  | _ => return (#[], {})

/-- The fillings of one marked binder (#2380): the binder's argument index in
the declaration's type, the sense constants the declaration's own type reaches,
and every filling in the listed theorems' types. -/
def describeNeutral (senses : NameSet) (memo : IO.Ref (Std.HashMap Name Reach)) (d : Name)
    (p : String) (theorems : Array Name) : MetaM (Json × NameSet) := do
  let base := Json.mkObj [("neutral_declaration", Json.str d.toString), ("parameter", Json.str p)]
  let some info := (← getEnv).find? d
    | return (base.mergeObj (Json.mkObj [("blocked", Json.str "unknown declaration")]), {})
  let names ← forallTelescope info.type fun xs _ =>
    xs.mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
  let some i := names.findIdx? (· == p)
    | return (base.mergeObj (Json.mkObj [("blocked", Json.str "not a binder of the declaration's type")]), {})
  -- The declaration's own reach, as `describeRecord` and the full reach of
  -- the sense constants it states give it.
  let body := if senses.contains d then Expr.const d [] else match info with
    | .defnInfo v => v.value
    | _ => info.type
  let own ← exprReach senses memo body
  let mut unfolded : NameSet := own.unfolded.insert d
  let mut out : Array Json := #[]
  for t in theorems do
    let some tinfo := (← getEnv).find? t
      | do out := out.push (Json.mkObj [("theorem", Json.str t.toString), ("found", Json.bool false)]); continue
    unfolded := unfolded.insert t
    let (fillings, u) ← forallTelescope tinfo.type fun xs body => do
      let mut acc : Array Json := #[]
      let mut used : NameSet := {}
      for x in xs do
        let (j, u) ← fillingsIn senses memo xs d i (← x.fvarId!.getType)
        acc := acc ++ j
        used := u.foldl (·.insert ·) used
      let (j, u) ← fillingsIn senses memo xs d i body
      return (acc ++ j, u.foldl (·.insert ·) used)
    unfolded := u.foldl (·.insert ·) unfolded
    out := out.push (Json.mkObj [("theorem", Json.str t.toString), ("found", Json.bool true),
      ("fillings", Json.arr fillings)])
  return (base.mergeObj (Json.mkObj [("index", toJson i), ("own", sortedNames own.senses),
    ("theorems", Json.arr out), ("unfolded", sortedNames unfolded)]), unfolded)

def moduleOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: lean --run scripts/SenseInclusions.lean <input.json>"; return 2
  let input ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let root ← IO.ofExcept (input.getObjValAs? String "root_module")
  let names := (← IO.ofExcept (input.getObjValAs? (Array String) "sense_constants")).map String.toName
  let records := ((input.getObjValAs? (Array String) "records").toOption.getD #[]).map String.toName
  let neutral := (input.getObjValAs? (Array Json) "neutral").toOption.getD #[]
  let neutral := neutral.filterMap fun item =>
    match item.getObjValAs? String "declaration", item.getObjValAs? String "parameter" with
    | .ok d, .ok p =>
      some (d.toName, p, ((item.getObjValAs? (Array String) "theorems").toOption.getD #[]).map String.toName)
    | _, _ => none
  let senses : NameSet := names.foldl (fun s n => s.insert n) {}
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName }] {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<sense-inclusions>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env }
  let full ← IO.mkRef ({} : Std.HashMap Name Reach)
  let direct ← IO.mkRef ({} : Std.HashMap Name Reach)
  let positive ← IO.mkRef ({} : Std.HashMap Name Reach)
  let run : MetaM (Array Json) := do
    let mut out : Array Json := #[]
    let mut unfolded : NameSet := {}
    for n in names do
      let (j, u) ← describeSense senses full n
      out := out.push j
      unfolded := u.foldl (·.insert ·) unfolded
    for n in records do
      let (j, u) ← describeRecord senses direct positive n
      out := out.push j
      unfolded := u.foldl (·.insert ·) unfolded
    for (d, p, theorems) in neutral do
      let (j, u) ← describeNeutral senses full d p theorems
      out := out.push j
      unfolded := u.foldl (·.insert ·) unfolded
    let mut spans : Array (String × Json) := #[]
    for n in unfolded do
      if let some ranges ← findDeclarationRanges? n then
        if let some m := moduleOf (← getEnv) n then
          spans := spans.push (n.toString, Json.mkObj [
            ("module", Json.str m.toString),
            ("start", toJson ranges.range.pos.line),
            ("end", toJson ranges.range.endPos.line)])
    return out.push (Json.mkObj [("spans", Json.mkObj spans.toList)])
  let (out, _) ← (MetaM.run' run).toIO ctx state
  IO.println (Json.arr out).compress
  return 0
