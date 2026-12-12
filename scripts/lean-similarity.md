# Find a Lean law under different names

Use this before proving a fresh statement, alongside the
[reuse review](../docs/systematic-corpus-loop.md#reuse-review). From the repository
root, after `lake build`, pass a fully qualified declaration name.

```sh
lake env lean --run scripts/LeanSimilarity.lean \
  TruthCore.Causality.ActualizationConstituency.UniformRoleLaw
```

To look for laws you could import without creating a cycle, add `--prior`.

```sh
lake env lean --run scripts/LeanSimilarity.lean \
  TruthCore.Causality.ActualizationConstituency.UniformRoleLaw --prior
```

This excludes the module defining the input declaration and all modules
that import it directly or transitively. They contribute neither hits,
proof links nor reference weights. Other branches of the selected scope
stay searchable, even if the query module has never imported them.
The JSON field `prior` records this choice. This filter uses the built
dependency graph. It gives no information about Git chronology.

The optional positional arguments are a positive limit (default 5), a scope
module (default `TruthCore`) and a separately built draft module. The scope
includes the module and its transitive imports in the same package namespace.
A narrower scope can focus the search on one argument family. Here the draft
can reference earlier laws, and only the earlier import closure supplies hits.

```sh
lake env lean --run scripts/LeanSimilarity.lean \
  TruthCore.Causality.ActualizationConstituency.UniformRoleLaw 5 \
  TruthCore.Causality.IntentionalUnity TruthCore.Causality.ActualizationConstituency
```

For a new file outside the build, compile it first. For example, with
`Scratch/Draft.lean` declaring `Trial.law`, run

```sh
lake env lean -o Scratch/Draft.olean Scratch/Draft.lean
LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}" lake env lean --run scripts/LeanSimilarity.lean \
  Trial.law 5 TruthCore Scratch.Draft
```

Use trusted local builds only. This command loads compiled modules, including
their initializers. It does not rebuild or check that the source still matches
the build. Rebuild changed modules and their dependents before searching.

## Reading the JSON

`query` and each row in the ranked `matches` give the declaration name, module,
module-relative source file, one-based line and column, and the complete
Lean type printed with `pp.all`. Entries without source ranges, including
some generated equation lemmas, contribute to the search statistics but
are skipped in the results. A query itself can have a null location. For
definitions returning `Prop`, `predicate` also shows the stored body with
fully qualified names. `component` is empty for a whole match. Each `L` or
`R` follows a left or right branch of the candidate's outer conjunction.
For a theorem declared as just a named proposition, `compared` identifies
the statement the query expanded. The search excludes both the input and
its expansion before calculating weights. `direct_theorems` identifies in-scope
theorems whose complete type is the hit itself, without assumptions or
instantiation outside that proposition.
Read **all** premises and check the sense, quantifier scope and witnesses
before trying an application in Lean. A score of 1 can still join different
propositions. A missed hit gives no evidence of novelty.

The search examines public definitions, theorems, opaque declarations,
axioms and constructors. For a predicate definition it compares the stored
body including its parameter binders. For other declarations it compares
the type. It does not inspect proof terms or recursively unfold references.
`structure_score` is multiset Dice similarity on hashed subtrees and local
parent-child patterns. Binder names and constant names disappear from these
patterns. Binder kinds, argument order and bound variable indices survive
in subtree hashes. The other signal is the fraction of weighted query
references covered by the candidate. Each reference starts with weight
`log((candidates + 1) / declarations_referencing_it)²`. To discount names
that usually occur together, each declaration splits one unit of credit
among its distinct query references. Multiply each weight by the average
credit across the declarations using that reference. References absent
throughout the search scope receive zero weight.
`shared_constants` lists the overlap. `score` averages the two signals
or uses structure alone when no candidate references any query constant.

## Reproducing the reuse audit

The [audit's §5](../docs/notes/reuse-audit-2026-12-10.md#5-retrieval-gap-measured-not-fixed)
uses the merge base of the #2250 branch, `44f3d3825`. To test the full
historical library, use a separate prepared checkout at that revision
and keep the path to this script. Add only the original draft and leave
`TruthCore.lean` and its generated imports unchanged.

```sh
git show 5d39190c5:TruthCore/Causality/ActualizationConstituency.lean \
  > TruthCore/Causality/ActualizationConstituency.lean
lake build TruthCore TruthCore.Causality.ActualizationConstituency
for law in UniformRoleLaw IndexedRoleAccount; do
  lake env lean --run "$SCRIPT" \
    "TruthCore.Causality.ActualizationConstituency.$law" 5 TruthCore \
    TruthCore.Causality.ActualizationConstituency | jq '.matches[].name'
done
```

With Lean 4.35.0, the full historical scope supplied 37,819 candidates.
The `UniformRoleLaw` query put both audit targets in the top five. Its second
and third hits also identified the proof declarations
[`identityAndRankingLaws`](../TruthCore/Results/Causality/ImitabilityPlurality/Solution.lean#L18)
and [`localOperationUnityLaws`](../TruthCore/Results/Causality/IntentionalUnity/Solution.lean#L48).
The shared `ConstitutivelySimple` assumption helps the search find both.
Compare the additional conditions on realizers, indices and operations
before attempting to use either proof.

The shorter `IndexedRoleAccount` query shares only `Eq` with the library
and misses both targets. Prefer the whole law when the surrounding
premises are available. The following names omit the `TruthCore.` prefix.

| Rank | `UniformRoleLaw` | `IndexedRoleAccount` |
| --- | --- | --- |
| 1 | `Causality.IntentionalUnity.PosteriorConstitutionLaws` | `Causality.TemporalActualization.ReciprocalConstraint` |
| 2 | `Causality.ImitabilityPlurality.IdentityAndRankingLaws` | `Causality.FirstMoverNecessity.IdentityScopedEsseReception` |
| 3 | `Causality.IntentionalUnity.LocalOperationUnityLaws` | `Modal.MirrorCollapse.DecreesExclusiveAt` |
| 4 | `Results.Causality.PossibiliaContent.simpleBearerHasNonRealStandIn` | `English.VanRoojen.ExpressivistMoralMeaningInvariantReading` |
| 5 | `Results.Causality.PossibiliaContent.realStandInsGiveNoGoodGeneralFavouring` | `English.VanRoojen.ValidityRequiresConstantMeaningReading` |

The routine regression in `python3 -m unittest discover -s scripts -p test_lean_similarity.py`
uses the earlier `IntentionalUnity` import closure from the current checkout.
It needs no Git history.
