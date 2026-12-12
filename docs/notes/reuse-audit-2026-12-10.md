# Reuse audit (2026-12-10)

Owner direction, 2026-12-10, lane C. The question: do agents build on earlier research, or do they rediscover it? Where they rediscover it, at which stage does the duplication enter, and which check would have caught it?

Short answer:

- Workers find and build on prior work when they **plan**. They found it mostly by grep over notes and through the program issue #2145, not through the retrieval commands.
- Duplication enters when they **build Lean**. A module re-encodes a law that an earlier module of the same program already proved, while its note claims a reuse that no Lean backs.
- Three things let that through:
  1. parallel lanes merged in one train and never reconciled;
  2. prose reuse claims that nobody checked;
  3. reviews that do not test reuse.

This PR adds an advisory check for (2), and review and reconciliation rules for (3) and (1). The three concrete reuse gaps go to follow-up issues.

The four audit files are kept verbatim in [`reuse-audit-2026-12-10/`](reuse-audit-2026-12-10/), with local checkout paths replaced:

- three blind-worker memos: [`q1-memo.md`](reuse-audit-2026-12-10/q1-memo.md), [`q2-memo.md`](reuse-audit-2026-12-10/q2-memo.md) and [`q3-memo.md`](reuse-audit-2026-12-10/q3-memo.md);
- the Lean-level duplication audit: [`dup-check.md`](reuse-audit-2026-12-10/dup-check.md);
- its import-closure script: [`closure.py`](reuse-audit-2026-12-10/closure.py).

## 1. Method

1. **Blind test.** Three fresh workers each received a question that program #2145 had already investigated, in a clean clone at `main` `64012e770`, with no hint that prior work existed. They were told to orient and plan only: find prior work, state the current assessment, mark each planned step new or reuse, and list approaches to avoid. Nothing was built.
   - Q1: Can possibilities exist without a mind?
   - Q2: Could the ultimate foundation be an impersonal value principle?
   - Q3: Can an impersonal, noncognitive foundation favour one contingent outcome "because it is good"?
2. **Lean-level duplication audit.** The audit took three modules of the #2145 program merged on 2026-11-29:
   - ActualizationConstituency (#2250);
   - SuppliedInference (#2258);
   - FunctionHistory (#2261).

   For each, it computed the transitive import closure (`closure.py`) and compared every new declaration with the program's earlier modules and with older modules. It also read the committed review files and the PR timing.
3. **Replay of the new check (this PR).** `truth reuse-claims` was run over the 200 merged PRs #2160–#2432, each against its own merge-base (§4).
4. **Retrieval measurement.** The retrieval commands were rerun on the duplicated case at #2250's base and at current `main` (§5).

## 2. Blind test: results

| | Q1: possibilities without a mind | Q2: impersonal value principle | Q3: impersonal favouring "because good" |
|---|---|---|---|
| Direct prior work found | Lane H1 of #2145 (attempt `0d8b9153`, PR #2180, result `19d5872a`), its continuations `b45aef67` and `82832441`, the favouring ancestors `421caba9` and `6429463e`, and the modal and eternal-truths family | Lanes C and 4 of #2145 (`e03ee9b6`, `421caba9`, `6429463e`, `0d8b9153`, `7ee3e5eb`), the earlier prose comparisons, and the concrete-cause premise `82eeeb3c` | Will versus chance (`ec6627bf`), GoodFavouring (`652f9917`, `da0125fd`, `b5fe7a87`), the #2145 sections, PracticalSpecification `4be0f774`, PR #2422 |
| Current assessment stated | Parity at `cde7f1dd`; the bare-modal version is probably weaker for the personal side | X3 at parity at `d1fb6414`/`cde7f1dd`; X2 orthogonal to intellect; X1 unexamined | Will adds governance by an apprehended good; the personal/impersonal line sits at `3b40009e`/`d1fb6414` |
| How it was first found | `truth novelty` (its top attempt hits led to the lineage), then grep and issue #2145 | grep for `axiarch`, then `truth brief --question`, then issue #2145 | grep for `GOD_4` and `WillVersusChance`, then `truth context 66aecdd7`, then `truth novelty` |
| What the plan marks new | A favouring-free treatment of bare modal plurality (grep found none); pricing horn 1 for possibility; a determinacy test | X1, an abstract value principle as the sole foundation (the esse-root-leaves audit records "no record"); the bearer question; registering the inclusive reading of (b), lane C's undone next test 5 | A will-recognition bridge with BECAUSE_OF_GOODNESS_3 explicit; the modal profile of favouring. Both are recorded as open next tests; the worker checked that neither was delivered |
| What the plan reuses | `PossibiliaContent`, `AxiarchicFoundation` stand-ins, the **`ImitabilityPlurality` symmetry laws**, argument `c5b14912` | `necessitating_reason_contingent`, the categorical/permissive table, `noBestSelectionAgainstFavouring`, `StoppingPoints.foundationNormTest` | `ImpersonalFoundationJoint`, `GoodFavouring`, `PracticalSpecification`, laws 5, 11 and 13 of will versus chance |
| Approaches it would avoid | Re-running H1 under a new name; defining A4 as a structural duplicate; Brentano's thesis as the bridge; equivocation on "simple" and "possibility"; arguing from the correctness of eternal truths; selection-effect induction; counting unusualness as a price | "Abstract objects are causally inert" as a question-begging objection; an opaque `Requiredness` flag; structural tests against A4; counting the absence of natural cases as evidence; counting categorical collapse as a personal advantage; citing Leslie as a noncognitive proponent | Treating Θ.5/DNP_inv as evidence; structural tests against A4; definitional defeat; demanding contrastive explanation at an invariant source; level equivocation; claiming that a new will route discharges anything |

**Scoring:**

- Each worker found the direct prior answer and its recorded current assessment.
- Each classified every planned step as new, reuse or continuation.
- Each listed the approaches that earlier records had rejected, with their reasons.
- None proposed to redo a completed test. Each proposed new step was an explicitly recorded open next test or a named gap that the worker had checked against the records.

At planning time, reuse works.

**Limit:** these are plans. The blind test did not exercise the build stage, which is where the audit found the duplication. Q1's plan proposes to reuse the `ImitabilityPlurality` symmetry laws, the same law that #2250's Lean re-encoded instead of composing (§3). Knowing a law at planning time did not stop #2250 from rebuilding it.

## 3. Lean-level duplication

The full tables are in [`dup-check.md`](reuse-audit-2026-12-10/dup-check.md). Summary:

| Module (PR) | Verdict | Duplicated, or connection missed | Existing declaration | Follow-up |
|---|---|---|---|---|
| ActualizationConstituency (#2250) | Partly rediscovered | The role half (`IndexedRoleAccount`, `UniformRoleIndex`, `DifferentRoleProfiles`, `IndexFaithful`, `UniformRoleLaw`, `RoleGroundTrilemmaLaw`, `RoleIndexAuditLaw`, `IndexedControl`) re-encodes "simple bearer, shared realizer, so a difference needs an extra discriminator". It is proved from scratch by `rw [hSimple …]` congruence. The note says result `28f1b4f2` "is reused", but no Lean of the PR references it. `SupportLocal` and `ProperVariation` hand-roll factor-through and controlled-dependence shapes; those are pattern analogs, not restatements | `ImitabilityPlurality.IdentityAndRankingLaws` (`28f1b4f2`) and `ImitabilityPlurality.Control.IdentityAndSymmetryControls`; `IntentionalUnity.LocalOperationUnityLaws` (`b1da92ca`); `GoodFavouring.DependsUnder`, `AppetiteStandard.FixedBy` | #2433 |
| SuppliedInference (#2258) | Built on, minor restatement | `ProtocolCertificate` clauses 2–3 re-prove `RevisionUptake.Screening` clause 1 by `rfl`. `SourceCovers`/`OnlySourceInputs` are not compared with the older supply notions | `RevisionUptake.Screening` (`5ba7dd8f`); `DerivativeJointPower.Supply`; `Explanation.ActualExerciseExplanation` | #2435 |
| FunctionHistory (#2261) | Built on | The essential-function rival is left as an unencoded application bridge | `AppetiteStandard.NaturalState`, `NaturalAppetite`, `NaturalStateAdUnum` (`05a4e794`) | #2434 |

**Timing.** #2249 (SemanticGrounding) and #2250 were opened four minutes apart, and #2258 an hour later. All three merged in the same train at 18:43:55Z on 2026-11-29. #2249 and #2250 were parallel branches, not a base for one another. FunctionHistory's note says it read them "without importing or reconciling their changes". No reconciliation pass followed the train.

**Reviews.** `docs/reviews/pr-2250.md`, `pr-2258.md` and `pr-2261.md` are summary-only extracts. None of them contains a finding about reuse or redundancy. The recorded challenges concerned `restates_conclusion` (#2190), placement, `tests` notes and disambiguations.

## 4. Mechanical check of prose reuse claims (this PR)

`truth reuse-claims --base REV [--head REV]` (`truth/src/reuse_claims.rs`; [README](../../truth/README.md#reuse-claims)) reads the notes and record prose fields that are new or changed since REV. It finds sentences that claim to reuse, import, compose or build on an earlier result, statement, definition or backticked Lean declaration. For each claim it checks whether the Lean the same diff changes names that declaration (for a result, its theorem or an import of its Solution). When the record cited just before an active verb is an earlier result ("result X composes Y"), the claim is checked in X's own Solution instead.

Unbacked claims print as `scout: reuse:` lines. In #2436 the check was advisory: it exited 0, and preflight and CI printed it without failing. It is a gate since 2026-12-11 (§8).

Validation on the audit's cases, each PR against the merge-base of its head with its merge commit's first parent:

- **#2250** (base `44f3d3825`, head `bf072cdf4`): one unbacked claim, the note's sentence on `28f1b4f2` (`docs/notes/actualization-constituency-grounds.md:32`). The same sentence's claim on the posterior-constitution result `697e2177` is reported as **backed** (`Restatement.lean` and `Solution.lean` name `IntentionalUnity.posteriorConstitutionLaws`).
- **#2261**: the claim "composes `RootDescent.acc_not_of_inherited`" is backed (`FunctionHistory/ControlProofs.lean`).
- **#2249**: 2 backed, none unbacked.
- **#2258**: 5 backed, none unbacked. The `rfl` re-proof in #2258 makes no reuse claim, so this check cannot see it. That case needs the review rule.

Replay over the 200 merged PRs #2160–#2432 (127 of them change Lean) found 82 backed and 6 unbacked claims. The 6 are 4 distinct sentences, because a later PR that rewords a sentence meets it again:

| Sentence | PRs | Reading |
|---|---|---|
| `actualization-constituency-grounds.md`: `28f1b4f2` "is reused" | #2250 | True positive (the audit case) |
| `apprehension-and-emergence.md`: "the reused `DerivedIntentionality`" | #2301, #2312 | True positive: `ApprehensionOrigin` imports `ChineseRoom` and opens `Frame` and `UnderstandsIntrinsically`, but never uses `DerivedIntentionality` |
| definition `dd58c571` note: "reuses the CausalityFrame primitives …, GivesAt (`158301bc`)" | #2288, #2311 | Imprecise citation: the note cites the sense definition `158301bc`, whose `lean_declaration` is `SustainingCausation.BeingGiving`, while the Lean uses the frame's `GivesAt` field |
| definition `127126f2` note: "reuses … the role/realizer distinction `75d4dd78`" | #2192 | Reuse of a sense rather than a declaration. The definition's `lean_declaration` (`ImitabilityPlurality.Control.OneActApprehendsModes`) is not used; whether the distinction is reused in substance is a review question |

Three kinds of noise found in earlier runs were fixed before this table was made:

- claims about earlier work in a table row, now checked against the nearest cited result's Solution;
- objects outside the verb's clause, now cut at `;`, dashes and "and is …";
- the noun "import" and generated corpus files such as `corpus/sense-inclusions.json`, no longer read.

What the check cannot see:

- duplication that no prose claims to be reuse (the #2250 role laws, apart from the one sentence; the #2258 `rfl` clauses);
- the reuse of a sense rather than a declaration;
- claims made only in PR bodies.

Those stay with the review rule below.

## 5. Retrieval gap (measured, not fixed)

Retrieval commands the blind workers actually used:

| Command | Q1 | Q2 | Q3 | dup-check |
|---|---|---|---|---|
| grep over `docs/notes`, `corpus`, `TruthCore` | yes (main route) | yes (main route) | yes (main route) | yes |
| `gh issue view 2145`, `gh issue/pr list` | yes | yes | yes | `gh pr view` |
| `truth novelty` | yes: "partially-recorded" 13/14; its top attempt hits led to the lineage | no | yes: "partially-recorded" 10/13; its top note hits were §69/§67 | yes: noisy, no program-module hit |
| `truth brief --question` | no | yes | no | no |
| `truth dossier` | yes | yes | yes | no |
| `truth context` | no | no | yes | no |
| `truth index search` | no | yes (two queries; only the gap) | no | no |
| `truth related` | no | no | no | yes (6 statements) |
| `truth inspect`, `truth orphans --standings` | yes | no | yes | no |
| `truth semantics`, `truth reviews` | no | no | no | no |
| Python scans of corpus JSON | yes | yes | yes | no |

Measured on the duplicated case:

- **At #2250's base** (`44f3d3825`):
  - `truth related b63a60ae` (the operation-unity law of IntentionalUnity, the module #2250 imports) ranks `5539cab9`, the conclusion of the identity/ranking result `28f1b4f2`, second.
  - `truth related f4180d0c` (root simplicity) does not list it in the top 15.
  - `truth novelty` with a plain statement of the pattern ("a simple bearer whose responses factor through one shared realizer: a difference in responses needs an extra discriminating index") returns no program-module item, only word matches.
  - `truth index search` with the pattern's words returns nothing.
- **At current `main`**: `truth related 6d9978bd` (a #2250 role statement) lists `5539cab9` fifth and `b63a60ae` sixth, after four siblings. Both are listed as neighbouring statements through the shared definition `d6912ecb`, not flagged as the same law. The dup-check's own reading of `related` on six statements of the three modules reported only siblings and ExerciseContribution/ActualExerciseExplanation neighbours.

So the prior law could be found from the right seed, and #2250's author knew of it: the note cites `28f1b4f2`. Retrieval of the record was not the missing step. What no command does is compare a **Lean declaration being written** with existing declarations:

- `truth index` holds corpus records and note sections, but no Lean declarations;
- `related` and `novelty` rank records by text and graph links, not by the shape of a law.

A re-encoding under fresh names over a new index type shares no words and no links with the law it repeats.

**Proposed improvement (not implemented).** Add the `TruthCore` declarations to the `truth index` projection, one row per declaration:

- full name, module and docstring;
- the constants its type uses (for example `Function.FactorsThrough`, `Subsingleton`, `Function.Injective`), taken from the elaborated types that `bind-check` and the structure exporter already produce;
- a binder skeleton with names erased.

Then:

- `truth related --lean DECL` lists the declarations with the most shared constants and the same skeleton, first among modules in the same program's import closure;
- `novelty` gets a "Lean declarations" section.

Acceptance test: at #2250's base, run the query on the new `UniformRoleLaw` or `IndexedRoleAccount`. `ImitabilityPlurality.IdentityAndRankingLaws` and `IntentionalUnity.LocalOperationUnityLaws` should appear in the top five. A cheaper first step indexes only declaration names, docstrings and used constants, with no skeleton.

## 6. Conclusions and the three failure modes

1. **Parallel lanes of one program were never reconciled.** The #2145 lanes merged as one train. #2250's role laws and the earlier `ImitabilityPlurality`/`IntentionalUnity` laws were left with no relating lemma and no recorded reason to stay apart. FunctionHistory read #2249/#2250 without reconciling them. *Rule added:* when a train merges parallel lanes from the same program, the coordinator runs one reconciliation pass that connects sibling modules (an import or composition, or a relating lemma) or records in the program's handoff why they stay separate ([`docs/systematic-corpus-loop.md`](../systematic-corpus-loop.md#reconciling-parallel-lanes-of-one-program); one line in `AGENTS.md`).
2. **Prose reuse claims were unchecked.** "`28f1b4f2` is reused" passed author, challenge and merge with no Lean reference behind it. *Check added:* `truth reuse-claims`, advisory, in `scripts/preflight.sh` and CI.
3. **Reviews did not test reuse.** No review asked whether a new structure, primitive or law is an existing one. *Rule added* (AGENTS.md Review guidelines; procedure in [`docs/systematic-corpus-loop.md`](../systematic-corpus-loop.md#reuse-review)): for every new Lean structure, primitive or law, the reviewer names the closest existing declarations (found with `truth related` and a grep of `TruthCore/`) and says why the new one is not one of them. A prose reuse claim must be backed in Lean. The pattern is item 15 of the [recurring semantic defects checklist](../systematic-corpus-loop.md#recurring-semantic-defects-pre-push-checklist).

None of the three modules is a wholesale rediscovery. The concrete gaps are one block of redundant vocabulary, two `rfl` re-proofs and a few unrecorded relations to existing notions. They do not change any premise, result or assessment. They are the follow-ups below.

## 7. Follow-ups

- #2433: relate ActualizationConstituency's role laws to `ImitabilityPlurality.IdentityAndRankingLaws` / `28f1b4f2` (a relating lemma or a recorded difference), and correct the note's reuse claim.
- #2434: compare FunctionHistory's unencoded essential-function bridge with `AppetiteStandard.NaturalState` / `NaturalAppetite`.
- #2435: in SuppliedInference, cite `RevisionUptake.Screening` instead of the `rfl` re-proofs, and compare `SourceCovers` with `DerivativeJointPower.Supply` and `Explanation.ActualExerciseExplanation`.
- The retrieval improvement of §5, when selected.
- Making `truth reuse-claims` blocking is an owner decision, as for the scout's rule. The replay in §4 is the evidence for it. Decided on 2026-12-11; see §8.

## 8. The gate is blocking (2026-12-11)

Owner decision, 2026-12-11 ([decision record](../decisions/2026-12-11-04-reuse-check-blocking.md)). The rule is stated once, in the [reuse review](../systematic-corpus-loop.md#reuse-review), item 3. This section records the scope chosen and the measurement behind it.

**Scope.** The §4 replay left two kinds of unbacked claim. The three findings on a result or a backticked declaration (#2250, and one sentence met in #2301 and its train #2312) were true: no Lean of the diff used the cited theorem or declaration. The three findings on a definition (one sentence in #2288 and its train #2311, one in #2192) were not: both definition notes describe a faithful use of a sense whose one `lean_declaration` the new Lean does not name.

- Definition `dd58c571` says it uses the frame primitive GivesAt (`158301bc`). Its Lean uses the field `CausalityFrame.GivesAt`, which carries that sense by a `lean_parameters` tag; the record's `lean_declaration` is `SustainingCausation.BeingGiving`.
- Definition `127126f2` says it uses the role/realizer distinction `75d4dd78`. Its Lean imports `ImitabilityPlurality` and uses `ImitabilityPlurality.Control.realizer`; the record's `lean_declaration` is `Control.OneActApprehendsModes`.

So the gate fails only on result and declaration targets. An unbacked claim on a statement or definition stays an advisory `scout: reuse:` line. No allowlist or marker was added: with that scope the replay shows no residual false-positive class that would need one.

A second change guards unchanged text. A sentence that the base holds in any note or record the diff changes or deletes is not read, so renaming a note or moving a sentence between files cannot fail the gate.

A third change came from running the gate on this note. The note and its memos describe and quote the reuse claims of other PRs (`28f1b4f2` "is reused"; table rows that classify a module as "built on" another). #2436 changes no Lean file, so the claims of these notes (63 when the probe ran) were counted as unchecked. In a diff that also changed one unrelated Lean file, 62 of them were reported unbacked, 52 of those on a result or declaration: a train that merged this note with a research PR would have failed on every one, and none is a claim about that diff. So a claim is now checked only in prose that is about the diff's Lean: a record the diff adds, or a note or record that names a Lean module the diff changes or a record the diff adds. A verb inside quotation marks is read as a quoted claim. With both, the same probe reports 56 claims, all unchecked, and the replay below is unchanged: each of its 99 checked claims is in prose that names its diff's Lean.

**Replay of the gate.** `truth reuse-claims --base M^1 --head M` on the merge commit M of each of the 229 merged PRs #2138–#2439 (one of the 230 listed was not in the clone); 142 of them change a Lean file:

| | Claims | PRs | Reading |
|---|---|---|---|
| Backed | 93 | | |
| Failing (`fail: reuse:`) | 3 (2 sentences) | #2250; #2301 and #2312 | All true: `28f1b4f2` "is reused" with no Lean reference; "the reused `DerivedIntentionality`", which only `Alternatives/ChineseRoom.lean` names |
| Advisory (`scout: reuse:`) | 3 (2 sentences) | #2288 and #2311; #2192 | Sense claims, described above |

The 8 most recent research PRs (#2389, #2390, #2392, #2393, #2394, #2396, #2399, #2400) have no finding of either kind and 3 backed claims. The curation train of 2026-12-11 against `main` has no claim.

**Limits of this evidence.** Two distinct failing sentences in 229 PRs are a small sample: they show that the gate fires rarely and fired correctly, not a measured false-positive rate. Three cases are known and stay with the review rule:

- a sentence about Lean that an earlier PR merged, written in a diff that changes other Lean, fails although the repository backs it. The replay has no such case. Its resolution is to name the earlier result as the subject, which is then checked in that result's Solution;
- a diff that changes no Lean file is not checked at all, and neither is a note that names no Lean module or new record of its diff;
- an audit or memo that names a module which the same diff changes is read as being about that diff, and its descriptions of earlier work can then fail. The replay has no such case;
- a claim reworded into a verb the detector does not read passes. That is gate-passing, and the review rule (an unbacked claim is a P1) covers it.

## 9. What to carry into the parent argument trial (2026-12-12)

**Keep the library. Narrow the reading list.** This is a retrieval
assessment at `21faec30d` on main and the additional local work at
`53e65c0a4`. The strategy PR `672b0066e` changes no result or proof.
Use the [parent argument comparison](../systematic-corpus-loop.md#from-a-disputed-premise-to-a-conclusion)
to decide which evidence matters to an individual question.

### What the graph can already supply

The table partitions results by their relation to the God-existence
target `8626f8a5`. It excludes the 22 historical results of superseded
arguments. The last column is restricted to the results added locally,
classified in the local graph. Some earlier results also acquire new
uses in that graph.

| Role in this comparison | Main | Added locally |
| --- | ---: | ---: |
| Conditional derivation on a route (`substantive`) | 577 | 83 |
| Support for a refutation of a recorded rival (`refutation_support`) | 20 | 0 |
| Tests and rival positions (`placed_diagnostic`, `placed_rival`) | 494 | 130 |
| Other connections to the target, including transcriptions and loops | 444 | 27 |
| Connection planned | 128 | 3 |
| Unplaced relative to this target | 1,475 | 2 |
| **Current results** | **3,138** | **245** |

Begin with the relevant derivations, strongest opposition and controls
for the particular premise. Read the actual hypotheses. Each of the
other connections needs its [provenance](../corpus-model.md) checked
before drawing conclusions. A transcription can propagate closure.
Counting it again as independent evidence would inflate support.
Several proofs can depend on one assumption. These categories say
nothing about how close we are to proving the target.

### What the graph alone misses

The compiled proof terms of 104 of the 245 additions reference earlier
registered theorems, directly or through local helpers. They draw on
79 distinct earlier results. Of these, 20 were unplaced with respect
to the God-existence target on main. For example, the
[assent proof](../../TruthCore/Results/Logic/InvestigatorAssent/Solution.lean)
uses `ThresholdBelief.support` (`2aab3e6d`) and
`ThresholdBelief.uniformBoundary` (`20268de2`). The former helps control
a joint risk. The latter supplies the lottery test against combining
separately favorable decisions. Neither observation about proof use
independently warrants the adopted loss rule.

For a deliberately conservative reading list, take the results unplaced
on main **both** for God-existence and for the wider project root, and
remove those referenced by another current registered proof on main.
This leaves 963 for targeted retrieval. Of those, eight already appear
in the proof dependencies of the local additions, including the two
examples above. A result can also be the final conclusion of a useful
study, contribute an objection, or guide an interpretation without ever
being cited by another proof. There is no basis here for deleting any
of the 963 or estimating the share of philosophical work that is wasted.

### Where the noise enters

Of 74,482 candidate ordered pairs of current results in the main
`lean-reuse` report, 72,209 were import-only contacts. Only 2,273
had a reference in the proof-term traversal. Searching by imports
alone would therefore return mostly irrelevant hits for the narrow
question of theorem use. It can still locate shared definitions.
Proof-term references measure syntactic dependence through project
code. They do not measure logical necessity, how a new proof was
discovered, or whether the earlier theorem has the intended meaning.

The [earlier manual comparison](reuse-audit-2026-12-10/dup-check.md)
exhibits duplication under different vocabulary. Use the
[structural search](../../scripts/lean-similarity.md) now available on
main to find candidates before opening a new module. Compare the
meaning, scope and exact types before importing or adapting a theorem.
Preserve failed attempts that identify which proposed step broke.

### Reproducing the comparison

At each revision after the corresponding Lean build, collect
`truth --json orphans --frontier-root 8626f8a5-9531-5da7-9ebd-f901e74b1129`
and, on main, `truth --json orphans` with the project root.
Use the result IDs in `reaching_results` and `groups[].results`.
Group the former by `provenance.category` and the latter by `state`.
Take the local additions by ID difference.

Run [LeanReuse](../../scripts/LeanReuse.lean) over module `TruthCore`
with all registered theorem names in `theorems`. Join the output by
theorem name to result ID. Intersect the earlier active IDs with each
new theorem's `proof_theorems`. For the import comparison run
`truth --json lean-reuse --review --usage-json FILE` with the main
export. Keep rows whose `source_result_id` and `result_id` are both
current. Count each ordered pair once. The wider library of unregistered
lemmas, sources, research notes and attempts has no such denominator.

## 10. Did the trial strengthen the case for God?

**It improved the defense of one inference. It left the comparison
between theism and its strongest alternatives where it started.**
I would keep the [method](../systematic-corpus-loop.md#from-a-disputed-premise-to-a-conclusion)
and change the way the coordinator picks and evaluates assignments.
The changes proposed below are recommendations for the next trial.

### What we actually tested

The coordinator chose a question about `56f68b40`. Could a challenge
to reasons for belief undermine the premise that something concrete
exists? Two Claude Opus 5.5 workers at high effort investigated the
credential objection and the occurrence of doubt separately. They saw
the same main-line evidence and method at `672b0066e`. Their exploratory
proofs compiled. The comparison with earlier work includes local
results at `53e65c0a4` beyond their checkouts. In particular,
[the existing assent test](investigator-assent.md#is-anything-concrete-present)
already favored affirmation on the inclusive reading. I should have given
the workers the relevant local proofs alongside the main-line baseline.

The question tested the ability to combine old results, challenge a
repair and return to an earlier decision. It was a poor test of whether
we can distinguish theism from an account that grants real thinking
and explains it physically. The [earlier assessment of this very
route](esse-root-leaves.md#g-overall-provisional-judgment-route-level-judgment-revision-conditions-and-next-test)
already judged the population premise strongly supported locally and
identified a different obstacle. That selection was the coordinator's
responsibility.

| Comparison | Before | What survived review |
| --- | --- | --- |
| Can a warrant theorist require a prior reason for every credential? | `97736a08` excluded the whole bundle. A model dropped prior transfer. | [The joint test](credential-repair.md) rules out extending that model under both warrant rules. Its replacement works but allows self-certification. With the rules retained, the problem is priority even though the credential has reasons. |
| Must the investigator identify the same bearer in every interpretation? | Earlier work already allowed an episode to supply the witness. | The second worker mostly recovered that option. The [integrated example](inquiry-presence.md#does-losing-belief-reasons-cost-the-argument-its-first-witness) tests changing witnesses under one standard. Assent alone survives in the pair. All answers survive if the empty inventory is admitted too. |
| Which answer about God should the investigator prefer? | The first premise had local support. Causal reach and identification remained in dispute. | Same judgment. Neither agent supplied a reason to change the comparison between accounts that grant the first premise. |

The implementation worker weakened a frozen existential target to
double negation. The coordinator rejected that change and retained
the constructive proof as a separate result within the new challenge.
The stronger proof takes excluded middle explicitly, just as the
parent already does. The [review record](foundation-comparison-review.md#credential-priority-and-assent-in-performed-doubt)
also distinguishes a permission to answer under an external standard
from an attributed reason to believe. The integrated comparison
and these corrections are coordinator work. This was one deliberately
small experiment without a control team. It cannot establish that the
new instructions outperform the old ones.

### Follow the effect to the conclusion

The first step in [the parent argument](../../TruthCore/Results/Causality/GradesAtBeingRoutes/Solution.lean#L91)
uses population together with non-trapping, grounding of contingent
individuals, excluded middle and the priority correspondence to
obtain a necessary first root. The remaining proof has to identify
that root with the relevant maximum, secure causal reach, transfer
perfections and justify applying the name. The present trial changes
no input after population. Both proposed witnesses use the same
classification commitment. The occurrence argument uses the
in-act interpretation of concreteness. Carrying it forward requires
keeping that interpretation on the same domain. Neither an episode
nor its thinker is thereby identified with the root.

There is a useful check further downstream. In the
[earlier comparison with a necessary root](investigator-assent.md#tests-and-present-assessment)
both assignments grant that root. One credits the source with the
recipient's being through an intermediary. The other gives credit
only to the immediate cause. The answers about God differ by
construction. Of the premises in that test only the rule about a
maximum causing the being of each other bearer varies. This is a
**sibling** argument (`3072e9df`). It accepts a grounding path where
the selected parent requires a direct ground. It illustrates the
remaining disagreement. It is neither a countermodel to the full
parent bundle nor evidence for which causal reading to choose.

If the trial disappeared, the prior answer on population and the
outstanding disagreement would both remain. What we would lose is
the ability to diagnose a specific failed repair and to demonstrate
the mixed-witness decision. Keep those findings. The
[connection plan](../../corpus/statements/eddb255b-e6a6-4387-925f-7a9660a6aef5.json)
explains why deriving F6 again from a witness obtained using its own
warrant assumptions would add no support.

A cumulative case can improve without defeating a worldview in a
single step. For example, an account can explain two phenomena
separately yet require incompatible commitments to explain them
together. Conversely, if its same underlying commitment explains
both, that success belongs in its favor. The
[existing assent proof](investigator-assent.md#what-would-justify-assent)
already distinguishes the risk of a shared error from the remaining
risks conditional on the common ground. The trial supplies no new
evidence for the weights in that test.

### Proposed instructions for the next assignment

The existing method already asks workers to return to the parent.
Change what the coordinator must show **before** dispatch and what
counts as a reason to stay on the question.

1. **Give the rival the proposed result in advance.** Start from the
   best current account on each side, including local checked work.
   If both can grant the target, name the further commitment that
   makes the conjunction matter. A shared premise can still supply a
   needed witness, resolve a real objection, or join another argument
   to force a new consequence. If none applies, move to the first
   consequential difference. Explain why this assignment takes
   precedence over the existing obstacle.
2. **Ask for contrasting predictions on the same case.** Give the
   workers the same individuals, evidence, definitions, prior results
   and parent theorem. Have one derive the best positive case and one
   construct the strongest surviving account with its own positive
   explanation. Each should try to break its own argument. If a
   meaning must change, test the bridge explicitly.
3. **Require a reason to choose.** Identify the disputed assumption
   that produces the difference. Seek support from outside the
   inference in dispute, including ordinary grounds or a commitment
   the rival already defends. Apply the same standard to the reversal.
   Check the consequence in Lean and test suspension separately.
   Preserve the original target when proof search fails. Give a
   weaker result a separate statement and test whether it still
   suffices.
4. **Compare the case with and without the finding.** Which rival
   survives, what additional commitment does it require, and what
   reason is there to resist that commitment? Which conclusion is now
   preferable, under which assumptions? Identify any premise the
   alternative derivations share. Trace the effect both to the
   immediate parent and to the case for God. Record whether a gap
   was closed, relocated, or only described more precisely. A credible objection can lose force or one
   account can gain a comparative advantage even while outright
   assent remains premature. If neither the reasons nor the judgment
   changes, retain the diagnostic and move to another question unless
   a specific further test could change the comparison.

### A better next brief

Grant an actual source, a real intermediary and a recipient. Hold
fixed what the source supplies. Can the intermediary make an
independent contribution to the recipient's **being**, or does the
source's contribution extend through it? Start from the
[existing exercise comparison](exercise-composition.md#provisional-judgment)
and the [alternative supply test](exercise-alternatives.md#which-records-were-exercised).
They already distinguish an exercised contribution from one held in
reserve. Repeating that distinction earns no further support.

Seek a reason why, in the chosen case, credit should extend or stop.
Test the strongest account that grants dependence of the intermediary
but denies dependence of this exercise. Show separately what follows
for `da09703b` in the path argument and for `d9fad785` together with
`cb1cdea9` in the direct argument. A case of transmitting work does
not establish transmission of being. A favorable instance cannot
establish a universal. A supported obstacle to either direction
would change what we should pursue next. This is a proposed test,
not a new selection of a research lane.
