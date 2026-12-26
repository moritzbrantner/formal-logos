# Axiom policy for Comparator results

Lean verifies **consequence**, not premise truth. Premises are advertised
statements, so they must never enter a proof as axioms. This page sets which
axioms a Comparator config (`results/<RESULT-ID>/comparator.json`,
`permitted_axioms`) may list. The owner decided it on #337 (2026-10-26),
together with the revision of AGENTS.md invariant 14 that adopts Mathlib.

## The rule

| Result | `permitted_axioms` |
| --- | --- |
| Its Solution does not import Mathlib, directly or through `TruthCore` modules | `[]`: the result stays zero-axiom |
| Its Solution imports Mathlib | `[]`, or exactly `["propext", "Classical.choice", "Quot.sound"]` |
| Its Solution imports Duper (owner decision 2026-11-19) | `[]`, or exactly `["propext", "Classical.choice", "Quot.sound"]` |

No other axiom is ever permitted: no `sorryAx`, no `Lean.ofReduceBool` or
`Lean.trustCompiler`, and no axiom declared in this repository. A result that
can be proved without the three keeps `[]`, even if it imports Mathlib.

`target/release/truth check` enforces this for every result record,
`scripts/scaffold_result.py` and `scripts/verify-result.sh` apply the same rule
(`permitted_axioms_error` in `scripts/corpus_records.py`, tested by
`scripts/test_axiom_policy.py`), and `scripts/verify-result.sh` refuses a
config that breaks it before Comparator runs. Comparator then rejects any
axiom the Solution uses beyond the config's list.

## Why these three

`propext` (propositional extensionality), `Quot.sound` (quotient soundness,
which yields function extensionality) and `Classical.choice` are Lean's
standard axioms. Mathlib's real numbers, limits and sums depend on them
throughout, so a proof that uses Mathlib's analysis cannot avoid them.

They are logical and mathematical, not philosophical, axioms. They do
carry one commitment that matters here: `Classical.choice` yields excluded
middle (`Classical.em`). A result that permits the three is a theorem of
classical logic. It must never count as evidence where excluded middle is
itself in question: the frontier around `STMT-EXCLUDED-MIDDLE` and the
intuitionist rival (`STMT-EXCLUDED-MIDDLE-WITHHELD-INTUITIONISM`) stay on
zero-axiom results. NanoDa's library check (`scripts/verify-library.sh`)
already permitted these three because they reach the library through Lean's
own core; per-result configs now permit them only for Mathlib results.

## Duper and lean-auto

Duper and lean-auto are approved dependencies for proof search (owner
decision 2026-11-19, `docs/decisions/2026-11-19-01-duper-lean-auto.md`).
Duper reconstructs a proof term that the kernel checks; its proofs use
`propext`, `Classical.choice` and `Quot.sound` (checked with `#print axioms`
on sample proofs, and by CI on `scripts/DuperAxiomAudit.lean`). So a
Solution that imports Duper, directly or through `TruthCore` modules, may
permit the three, as a Mathlib Solution may, and is a theorem of classical
logic with the same caveat about excluded middle.

lean-auto can also close goals without a checked proof: `auto.tptp.trust`
(the axiom `autoTPTPSorry`), SMT results without reconstruction, and native
evaluation (an `ofReduceBool`-style axiom from `Lean.Meta.nativeEqTrue`).
None of these is a proof here, and no such axiom may be permitted. An external
prover (Zipperposition) may only select premises or give hints; Duper must
reconstruct the proof. `truth discover` (`docs/discover.md`) collects every
proof's axioms, refuses any outside the three, and re-elaborates each
discovered theorem from its text before reporting it.

## What CI checks, and where the trust boundary lies

Three checks run in CI (`.github/workflows/ci.yml`):

1. **Comparator per result** (`scripts/verify-result.sh`). Each result's
   Challenge and Solution are built in a sandbox, exported, compared, and the
   Solution is checked by Lean and by NanoDa. Comparator enforces the result's
   `permitted_axioms`.
2. **Scoped NanoDa over the library** (`scripts/verify-library.sh`, on every
   run whose library changed). `scripts/TruthCoreConstants.lean` lists every
   declaration whose module lies under `TruthCore` (internal names skipped,
   as `lean4export` skips them by default); `lean4export` exports these
   together with the full dependency closure of each, from Mathlib and Lean
   core alike; NanoDa checks the whole export. Nothing a `TruthCore`
   declaration depends on is trusted without being checked. The script
   rejects any exporter diagnostic, because a Lean panic (for example on an
   unparsable name) prints and continues. Every formal/corpus change on `main`, the nightly
   run and any manual run check every `TruthCore` declaration. A pull request
   checks only the declarations of the modules whose build output its diff can
   affect: each changed module and every module that imports one transitively
   (`scripts/affected_results.py nanoda-modules`, passed as
   `verify-library.sh --modules`), each still with its full dependency
   closure. Every other module is unchanged from the PR's base commit, whose
   full check ran on `main`. A change that makes Comparator select every
   result (toolchain, Lake files, verifier, workflows) also runs the full
   check on the PR.
3. **Full NanoDa over everything the library imports**
   (`scripts/verify-library.sh --full`). Beyond check 2, this checks only
   imported declarations that no `TruthCore` declaration uses (about 285,000
   against 19,000 at the Mathlib adoption). These are fixed by
   `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, the NanoDa pin in
   `scripts/verifier-pins.env` and the set of non-`TruthCore` modules the
   library imports (`scripts/affected_results.py external-imports`). CI runs
   it once for each value of that key and caches a marker; a cache hit skips
   it. A PR runs it only when it changes one of those pin files; a new
   external import alone leaves it to the next `main` or nightly run. Its failure would mean NanoDa rejects a pinned Mathlib or Lean core
   declaration that nothing in this repository uses.

So no result relies on the marker: check 2 covers, on every library change
on `main`, every declaration that any `TruthCore` theorem can reach, and on a
PR every declaration whose build output the PR can change. The cached marker
records only that the unused remainder of the pinned dependencies passed once.
A NanoDa failure that a PR's scope missed still turns the next `main` or
nightly run red.

Comparator (check 1) runs on a PR only for the results the diff can affect
(`scripts/affected_results.py select`): those whose own records changed, or
whose Challenge or Solution module, or any `TruthCore` module either imports
transitively, changed. A change to the toolchain, the Lake files, the verifier
scripts or pins, `verifier/`, any tooling script or a workflow selects every
result, as does an unknown input or an unavailable exact diff. The explicit
`TOOLING_PATTERNS` exceptions cover the Rust `truth` CLI crate (including its
tests and frozen goldens), the root Cargo workspace, and these retrieval-only
harness inputs:

- `scripts/retrieval_benchmark.py`
- `scripts/retrieval_correctness_benchmark.py`
- `scripts/test_retrieval_correctness_benchmark.py`
- `scripts/testdata/retrieval-correctness-measurement.json`
- `scripts/testdata/retrieval-correctness-oracle.json`

A change confined to those inputs selects no result, since the Comparator path
runs neither `truth` nor the retrieval harnesses. The CLI tests, corpus, binding,
explorer, report and offline Python tests still run. The script/fixture exemptions
are exact paths; new or renamed helpers and neighboring fixtures retain the full
fallback. Mixed changes still select affected proofs and their NanoDa scope.
Every formal/corpus change on `main`, a nightly
scheduled run and any manual run select every result. Selected results that need
a Comparator run are split across parallel shards
(`scripts/verify-all.sh --shard INDEX/COUNT`), each running several at a time.

A selected result needs no new Comparator run when this checker already accepted
it for byte-identical inputs (`scripts/verification_ledger.py`, job
`comparator-reuse`). Its key is the SHA-256 of everything the verification reads:
the four verifier binaries as built, `verifier/**`, every script on the
verification path, the verifier pins, the actions that install the toolchain,
`lean-toolchain`, `lakefile.toml`, `lake-manifest.json` (so Lean, Mathlib and every
other package), the architecture and runner OS release, the result's ID, config
path and config, and the source of the Challenge, the Solution and every
`TruthCore` module either can reach. A change to any of them is a new key and so a
new verification. A result whose inputs cannot be listed completely gets no key and
is always verified. The rules around it:

- A shard writes a key only after `verify-result.sh` accepted the result, so a
  rejection is never recorded or reused.
- `main` reads only the ledger that runs on `main` wrote. GitHub keeps a pull
  request's cache out of reach of `main`; a pull request reads `main`'s ledger and
  its own.
- Whenever every result is selected, a random sample is verified again even when
  its keys are known, so each such run exercises the checker.
- Sunday's scheduled run and every manual run reuse nothing and verify every result.
- The `comparator` aggregate fails unless pending and reused results add up to the
  selection and the shards verified all pending ones. A lost ledger only costs time.

Check 2 is not reused: NanoDa still checks every `TruthCore` declaration of the
actual build on each of those runs.

A push to `main` does not repeat a job that the pull request already ran
identically (owner decision, 2026-12-26). `comparator-plan` looks for a pull
request's CI run that passed on the same Git tree (so the same sources, toolchain
and package pins, scripts and workflow), against a base with the same tree, with
the same selection of these jobs and on the same runner OS release. Only then
`main` leaves out `corpus-and-lean`, `corpus-explorer`, both browser jobs and the
configuration, structure and strength reports, which only the browser jobs read.

- Such a pass is at most 7 days old and comes from a branch of this repository.
  `comparator`, the last job of a run, stores it only when every selected job
  succeeded. A run that failed, was cancelled or skipped a selected job leaves none.
- Comparator, its random sample, NanoDa and the Rust corpus CLI job run on `main`
  as before, because `main` selects more for them than a pull request does. The
  ledger stays `main`'s own. `comparator-library` then writes the Lean caches.
- Nightly runs, manual runs and "Re-run all jobs" never look for a pass. Without a
  match, or when the lookup fails, everything runs.

The existing `comparator-plan` computes all heavyweight decisions from the
checked-out PR merge commit against its first parent, or a `main` push against
its previous tip (#568). Nightly and manual runs always request full coverage.
The Actions summary records the reason and each run/bypass decision.

For recognized prose-only changes (`docs/**/*.md`, agent skill files
`.agents/**/*.md`, and root `AGENTS.md`, `CLAUDE.md`, `README.md`, `CONTEXT.md`), `corpus-and-lean` retains import/doc
index checks, corpus validation, offline tests and the frontier report. It
bypasses Lean setup/build and binding;
the explorer and Comparator library jobs are skipped. A skip records unaffected
inputs, not a new proof certification. Other Markdown paths are not automatically
prose: an unclassified path takes the full safety path.

Direct `specs/*.toml` batch specifications and `explorations/*.toml` maps are
recognized declarative research metadata and retain offline corpus/source checks.
They do not themselves change compiled proofs: generated result JSON and Lean
files still select each affected result and changed module's reverse dependents.
Other extensions, nested paths and unknown inputs retain the full fallback.
The unconditional corpus pipeline validates changed TOMLs through read-only
`argument_batch.py records` / `map --allow-materialized-nodes`; an unavailable
diff validates all current supported TOMLs. Materialized map mode resolves
statement aliases by identity and accepts an originally new node that now
exists, while retaining missing-text, unknown-reference and undeclared-edge
errors. It does not check generated-output drift or certify proposed proofs.

Leaf Lean edits retain incremental builds, binding, affected result verification
and scoped NanoDa. Corpus/source JSON edits retain binding and offline source
metadata checks. Source acquisition is never a CI gate, including scheduled and
manual runs; see [source evidence](source-evidence.md#validation). Both retain explorer unit tests, which read corpus data, index
the real Lean declarations and compare frontier output. Explorer code
edits retain unit tests and both browser variants, with a freshly verified
configuration report from this workflow; report artifacts are never reused from
another head. The stable `comparator` aggregate rejects failed/cancelled work,
missing planner output, and unexpected skips of selected verifiers or the report
producer. Cache keys and the once-per-pin NanoDa marker keep their existing meaning.

The Rust corpus CLI job caches Cargo registry/git downloads and the workspace
`target` directory. Its key includes runner OS/architecture, the exact `rustc -vV`
and `cargo -vV` identity, workspace manifests/lockfile, Cargo/toolchain configuration
and crate inputs. The dependency-key prefix restores an earlier main build across
crate edits; Cargo fingerprints decide which units need rebuilding. Only main
writes the cache. Formatting, Clippy and tests (with the golden replay) run on
every job, including exact cache hits. A cold dependency/compiler key still
compiles normally; warm reuse saves compilation work, not CLI checks.

## Toolchain pin and rebuilding the verifier

`lean-toolchain` pins the exact Lean version that the Mathlib release in
`lakefile.toml` and `lake-manifest.json` requires (no floating `stable`). To
build:

```bash
lake exe cache get   # download prebuilt Mathlib .olean files
lake build
```

CI runs the same through `.github/actions/lean-setup` (`leanprover/lean-action`
with `use-mathlib-cache: true`). It restores TruthCore's `.lake/build` from the
latest `main` build for the same toolchain and manifest, so Lake's trace hashes
rebuild only stale modules and their dependents. Only `main` runs write that
cache.

`lean4export`, which Comparator and NanoDa use to read the built library, is
built for one Lean version. An export built for another version fails with
"incompatible header". After every toolchain bump, rebuild the verifier:

```bash
scripts/bootstrap-verifier.sh   # needs git, lake, cargo and go
```

It checks out the `lean4export` tag that matches the pinned Lean version.
To keep a separate verifier per toolchain, set `TRUTH_CORE_VERIFIER_HOME` or
`git config --local truthcore.verifierHome <path>`. `bootstrap-verifier.sh`,
`verify-result.sh`, `verify-library.sh` and `scripts/worker_env.py` resolve the
home the same way (the variable, then the Git setting, then
`~/.cache/truth-core-verifier`; `python3 scripts/worker_env.py --verifier-home`
prints it). `verify-result.sh` and `verify-library.sh` stop with a message when
the verifier's `lean4export` was built for a different toolchain.

### What Comparator compares

Comparator (`verifier/src/main.rs`) exports the Challenge and the Solution
module with the pinned `lean4export` and compares the two exports. For each
theorem in `theorem_names` it compares the statement (kind, name, universe
parameters, type), not the proof. For every constant the statements reach,
transitively through types and values, it compares the whole declaration:
kind, type, value, recursor rules and every other exported field. The proof is
checked by the axiom check, Lean and NanoDa.

Expressions are compared **up to `Expr.eqv`**: alpha-equivalence that ignores
the binder names and the binder annotations (`default`, `implicit`,
`strictImplicit`, `instImplicit`) of every `fun` and `∀`. An annotation is
still validated: a malformed one is rejected. Everything else is exact:
structure, de Bruijn indices, binder domains, constants and their universe
levels, sorts, literals, `let` and projections. (`lean4export` itself sets
every `let`'s `nonDep` flag to `false` and drops `mdata`.)

Annotations are not compared because the export does not carry them
faithfully. `lean4export` interns expressions in a `HashMap Expr Nat`
(`visitedExprs`, used by `getIdx` and `dumpExprAux` in `Export.lean` of the
pinned tag; its `removeMData` cache `noMDataExprs` likewise). The map uses
Lean's `BEq Expr`, which is `Expr.eqv`, and `Hashable Expr`, and both ignore
binder names and annotations. So an exported binder carries the annotation of
the first `Expr.eqv`-equal expression in the same export, which depends on
what else the module exports and in which order. An exact comparison rejected
declarations that are identical in Lean (#2159: a theorem `{n}` restated from
a lemma `(n)` that its proof uses; #1948: a definition whose value equals
`Subrelation`'s up to annotations, in a Solution that also uses
`Subrelation`), and it equally accepted a statement whose annotations differ
when the merge happened to hide the difference. The Lean kernel ignores
annotations, so nothing logical is lost: a Solution statement that differs
from its Challenge only in annotations states the same proposition and
passes. Do not reshape binders to satisfy Comparator.

The merge cannot make Comparator accept a different statement or value.
`lean4export` reuses an index only for an `Expr.eqv`-equal expression, so each
exported expression is `Expr.eqv`-equal to the one in the environment, and
Comparator's equality is exactly `Expr.eqv` of the two real declarations.
`verifier/tests/test_binder_info.py` runs the real exporter on both cases and
on logical changes that must still be rejected; it also pins the exporter's
merge, so a changed exporter fails it and this section is reconsidered.

### Private auxiliary constants in Comparator

Comparator follows every constant a Solution theorem uses and compares it
between the Challenge export and the Solution export. A proof that elaborates
through a private auxiliary of an imported declaration, such as the match
auxiliary `_private.….Nat.add_le_add_left.match_1_1` of a core lemma, can be
rejected with `constant does not match between challenge and solution:
_private.…` (seen on #2145, lane C round 3). The Challenge is an ordinary file
and the Solution a `module`, and the two exports need not agree on such a
private constant. The check is right to compare it; the fix is in the proof:
avoid the lemma whose proof goes through the private auxiliary and close the
goal by `omega`, `decide` or a public lemma instead. Comparator names the
offending constant, and its message adds this hint for a `_private` name.

To bump Mathlib, change `rev` in `lakefile.toml` to a release tag, copy that
tag's `lean-toolchain`, run `lake update`, rebuild the verifier, and run
`scripts/verify-all.sh`.
