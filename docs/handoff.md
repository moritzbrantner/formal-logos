# Current handoff

Updated 2026-12-16. It includes local work relative to `main` as of the commit that last changed this file (`git log -1 docs/handoff.md`); PRs it calls open may have merged since.

This file is the one current handoff ([AGENTS.md](../AGENTS.md#concise-reporting-and-persistence)). The coordinator alone edits it: in the PR that changes the state it describes, or in a short PR of its own at the end of a session. Workers return a delta to the coordinator and do not edit it. It links to the evidence and does not copy it. For the state of one statement, run `truth synthesis`, `truth brief` and `truth reviews`; this file does not track statements. A worker's target comes from the coordinator's brief. Work on a statement outside the programs below is in scope when the brief assigns it or when it is chosen under [Selecting work](../AGENTS.md#selecting-work-and-source-ingestion).

If the date above is more than a few days behind `git log`, treat every item as possibly stale and check the linked issue or PR before acting on it.

## Focus

The existence of God and the explicit bridges to divine attributes ([AGENTS.md, Current research focus](../AGENTS.md#current-research-focus)). Lane B (history, New Testament) is paused.

### The floor of meaning and the floor vocabulary

The [method of investigation](method.md) is binding. Its pages are
`/investigation`, `/investigation/floor` and `/investigation/board`,
generated from [investigation.json](investigation.json), and
`/investigation/calibration`, generated from
[calibration.json](calibration.json).

- [PR #2464](https://github.com/moritzbrantner/formal-logos/pull/2464)
  (method, coherence proof, pages) merged as `4c1c86f79`.
- [PR #2465](https://github.com/moritzbrantner/formal-logos/pull/2465),
  stacked on it, repairs basic terms, computes each term's state from
  `corpus/sense-inclusions.json` and adds the five tests of whether a
  brute foundation undermines itself
  (`TruthCore.Explanation.BruteFoundationTests`). Its
  [independent challenge](reviews/pr-2465.md) withdrew two repairs and
  one verdict; the corrections are not re-checked.
- [PR #2466](https://github.com/moritzbrantner/formal-logos/pull/2466),
  stacked on #2465, [challenged and re-checked](reviews/pr-2466.md):
  `TruthCore/Floor/Vocabulary.lean` states each basic term as a field of
  one structure or a definition from its fields, with the floor's
  statements and their rivals. `Models.lean` shows that the floor's
  answers hold together and that each rival but two has a model (none is
  proved for triviality, and for the ancestry gap only for its stronger
  brute case). `Adapters.lean`
  proves the older statements, taken at a vocabulary, the same as the
  new ones. The rule from existence to truth is the premise
  `ExistenceFactsTrue`, not a law. Epistemic reasons have three layers:
  called a reason, favouring, irreducibly normative. The method now
  states the rule for rivals as translation into the common vocabulary.
- [PR #2468](https://github.com/moritzbrantner/formal-logos/pull/2468),
  [challenged and re-checked](reviews/pr-2468.md), records the
  vocabulary in the corpus: one definition and one sense per term beside
  the existing senses, the floor statements and their rivals, and the
  relations between old and new statements. Its theorems are registered
  as eight results with a frozen Challenge
  (`TruthCore/Results/Floor/VocabularyChecks`, spec
  `specs/floor-vocabulary-checks.toml`). None of them reaches the root:
  two are placed as tests of older root-path statements and six carry a
  connection plan. No older record is relinked and no verdict changes.
- The vocabulary is frozen
  ([rule](corpus-model.md#freeze-of-the-floor-vocabulary), owner
  decision 2026-12-15): `scripts/floor_freeze.py check --base` fails a
  change to a non-theorem declaration under `TruthCore/Floor`, or to the
  meaning fields of a record bound to one, unless
  `corpus/floor-amendments.json` lists it with the committed review. It
  compares text; changes that enter through older modules the adapters
  fill from are not seen.
- [PR #2470](https://github.com/moritzbrantner/formal-logos/pull/2470),
  [challenged](reviews/pr-2470.md), moves the first question to the
  vocabulary: epistemic reasons in the thin sense. Both answers are
  statements of the vocabulary and carry the result of each of the six
  checks. The denial fails check 1 given one bridge, check 2 for full
  belief given four, and check 3 with none on one stated reading; the
  verdict is decided at check 1, at level 1. The board computes which
  questions are stated in
  the vocabulary and where the recorded checks first differ. The
  procedure is in
  [agent operations](agent-operations.md#moving-a-question-to-the-floor-vocabulary).
  The arguments on the root path still use the older statement. The
  doc comment of `NoReasons` was corrected by the first amendment.
  Merged as `e05c21a9f`.
- [PR #2471](https://github.com/moritzbrantner/formal-logos/pull/2471),
  [challenged and re-checked](reviews/pr-2471.md), adds the
  [calibration set](agent-operations.md#the-calibration-set): eight
  questions settled in `TruthCore/Logic/Calibration.lean`, the check
  results the author takes the method to give, and three runs by fresh
  workers without the key. It tests how a worker applies the method to
  well-known puzzles; it cannot show the method wrong. The first run
  showed three keys that left out premises their theorems take, and the
  challenge showed a fourth key wrong; the page says which questions
  count for which run. The corrections made after the re-check are not
  re-checked. Every run is by one model.
- [PR #2473](https://github.com/moritzbrantner/formal-logos/pull/2473),
  [challenged and re-checked](reviews/pr-2473.md), with the last
  corrections not checked again, puts an owner decision of 2026-12-16
  into the [method](method.md#verdict). At checks 1 to 4 a failure that
  needs bridges separates the answers only for a reader who grants them.
  Where the rejected answer also fails a later one of these checks with
  no bridge, and the preferred answer passes every check up to it, the
  verdict holds without those bridges. Lean proves it for pass or fail
  results and shows that the proviso is needed and that the price can
  differ for that reader
  (`TruthCore.Logic.MethodCoherence.bridge_free_failure_decides`). The
  board checks it on the rows that carry check results, which is one
  row. The verdict on epistemic reasons in the thin sense names both
  checks, 1 and 3, and no longer lists the bridge of check 1. It lists
  one condition in its place: the loss of the vocabulary's translation
  of a reason, on which the failure at check 3 rests.

The floor page counts a term as fixed only when the Lean type of each
listed statement uses the sense's declaration. The open terms and their
reasons are listed there. The vocabulary does not change those states:
the recorded statements still take free predicates. Beside each state
the page computes which of the term's statements a recorded equivalence
ties to a statement of the vocabulary.

Next, in order:

1. Move the remaining questions of the floor to the vocabulary's
   statements, one question at a time, by the procedure above. Each
   move still needs a record that the root path's statement is used
   with the vocabulary's filling; the connection plans of #2468 name
   that record for each statement. Each loss of a translation then
   becomes a condition of the verdict that uses it.
2. Verdicts for the premises the five tests name, on the first and
   second target of the board.
3. Wider floor work.
4. Three small repairs to the tooling, in one PR: `truth check` reports
   every error in one run; a record names the spec that generates it;
   page-only changes skip the long verification.

Owed from #2468 ([review](reviews/pr-2468.md)): seven disambiguations
keep a stale `resolution` text, with the paragraph on the new senses in
a `note`; the four carrier types and "descriptive facts" have no
definition record; the record of `38f44eff` links the thin sense while
naming the error theory; the mirror test covers only `formal_gap`;
the direct half of each of the six classical equivalences could be
registered on its own without axioms; the sense bridges on the strength
results record projections that hold by definition, which the bridge
rule in the corpus model does not provide for.

Owed from #2473 ([review and re-check](reviews/pr-2473.md)): the
board does not compute the price, for any reader; it rejects a bridge
the verdict holds without even where the same proposition is a
condition for another reason; it does not check the "without bridges"
clause on the accepted row, nor "by failure" and "by comparison"
against the check number; with rejected answers decided at different
checks the accepted row cannot be written, and the method does not say
what it names then. The row on `evidential-support` rests on the same
reading of check 3 and owes the same condition when it is run again
with recorded checks. The limit of the later check to checks 1 to 4 is
a simplification: a failure without a bridge at check 5 or 6 would also
do where no failure with bridges at check 5 precedes it. Which sense
"reason" has in check 3 of the method is not a question on the board.

Owed from #2471 ([review and re-check](reviews/pr-2471.md)): a run by
another model, with the sheet as the only file the worker can reach; a
comparison of the conditions a run lists with the bridges of the key;
coverage of the answers in Lean. The rule its procedure states for a
failure that needs a bridge (a reason to think the bridge holds, and
the same test for the mirrored derivation) is the method's text applied
to the set; the rows of the board have not been read against it. The
moved row gives no such reason for the bridges of its checks 1 and 2,
and the eight rows that name a deciding check without check results
cannot be read against it until they are moved.

Owed from #2470 ([review and re-check](reviews/pr-2470.md)): a check
of the corrections made after the re-check, for level 2 (the second
reviewer read Streumer's paper of 2013); `evidential-support` run again
with recorded checks; the correction of `38f44eff`; registration of
`noReasons_with_favouring_has_model`; the checks the board does not yet
make, listed at the end of the review.

Owed from #2465 ([review and re-check](reviews/pr-2465.md)): the
queued question on irreducibly normative reasons; "by tag" restricted
to a tag on the statement's own declaration; registration and reuse
notes for the test theorems; the check that reopened `variation`
applied to `something-occurs` and `evidential-support`; a derivation
cited for the weaker form of the bridge entries;
`notes/edition-1-floor.md` is stale on McTaggart.

### Paused at the owner's request after #2461

[PR #2461](https://github.com/moritzbrantner/formal-logos/pull/2461)
merged as `a75df30df` after the [checks](https://github.com/moritzbrantner/formal-logos/actions/runs/49019253359)
and [independent review](reviews/pr-2461.md). No further research assigned.
The [decision and paired histories](notes/learning-origin.md#decision)
address the producer's skill on `5cfae543`. Tracing a contribution
can warrant mediated credit. Requiring every productive start to be
independent forces every such start to belong to the giver under the
stated conditions. The rival survives. The alternative route shares
the earlier evidence. The [local assignment](notes/root-judgment.md#local-assignment-check-on-transfer)
and this comparison now use the same scene. Any future investigation
of `1ec205ed` should begin with [naming assent](notes/naming-assent.md).

### When does ruling out denial give reason to believe?

[Decision and tests](notes/root-judgment.md#decision) for `5cfae543`,
formal revision `2680bb61e`. [PR #2460](https://github.com/moritzbrantner/formal-logos/pull/2460)
merged as `d819f2de4` after the [checks](https://github.com/moritzbrantner/formal-logos/actions/runs/49014151394)
and [qualified review](reviews/pr-2460.md).
With a supplied root, stable identity and
the seven conditions give the description before naming. Under the
stated comparison, rejection of denial leaves a separate question of
evidential access. Keep the survey open and avoid returning its F6
output through population. For `b26c10a0` start at `b0e72763`.
Check for independent evidence that the source supplies the operative
power when a secondary specifies this effect.

The [local assignment check](notes/root-judgment.md#local-assignment-check-on-transfer)
at `5b5e80fc1`, [reviewed through `f66f82935`](notes/foundation-comparison-review.md#the-producers-skill),
keeps the producer's skill rank. Adding source credit
at the supporter and recipient, both below the source in skill, still
leaves the producer's own skill outside transfer. Check this case
before assigning further work on the recipient. At `8cc1e255a`,
`InquiryPresence` imports `InquiryAccuracy` and no longer declares
`accuracy`, `Permitted` or `AssentRequired`. The namespace stays the
same. The assignment check is outside the PR and registered results.

Two connections remain planned. For `ab5182f4` → `f56b2ee7`, show how
a gain over suspension gives an applicable consideration without
assigning a belief content to silence. For `7de452c3` → `ee4ab504`,
supply a bridge from assertibility to truth if a selective proof model
warrants it. The extensional proof markers allow only an empty
undecided stage.

### Can a first source enter the composition of a whole?

The [parent comparison](notes/component-dependence.md) returned to
`3367bf93`. [PR #2457](https://github.com/moritzbrantner/formal-logos/pull/2457)
merged as `5d7bbb1a1` after the [checks](https://github.com/moritzbrantner/formal-logos/actions/runs/48986417651)
and [qualified review](reviews/pr-2457.md). The [planning trial](notes/reuse-audit-2026-12-10.md#14-could-a-worker-use-a-single-proposition-without-repeating-the-work)
and two-world exercise through `3d4773285` on
`research/foundation-comparison` are local. Those examples passed
Lean and [review](notes/foundation-comparison-review.md#component-planning-trial)
with qualifications. They are outside the registered results.
The dependence route reaches GOD_4 conditionally.
Its key premise amounts to the desired exclusion under the source
assumptions. In the two-atom fusion model the first-component rival and priority
of all proper parts hold with every other input of `3367bf93`
(`repair`, result `df97b5c9`). The cause of the sum is numerically
distinct from it and a part of it. Retrieve this use with
`truth synthesis cb140912-a6dc-4e7a-a21c-be1d5a6e5804` and
`truth context 3367bf93-3e4c-43c0-b31b-06375e7c4685`.

The new local [decision exercise](notes/reuse-audit-2026-12-10.md#15-did-the-assignment-change-the-decision)
at `17e3e2148` passed Lean and the [qualified challenge](notes/foundation-comparison-review.md#uniform-portions-and-the-accuracy-rule)
through `2a0686885`. It applies the existing accuracy rule to two
interpretations. Across both, the rule permits all three answers on
component dependence, sufficiency of naming and spacetime parthood.
With coverage and the shared background, it requires assent on the
first two and rejection of universal spacetime parthood. The added
exercise depends on local work and is outside the registered results.

The [middle unit comparison](notes/uniform-portion.md) merged in
[PR #2458](https://github.com/moritzbrantner/formal-logos/pull/2458)
as `b3745f44c` after the [checks](https://github.com/moritzbrantner/formal-logos/actions/runs/48992203792)
on `7aff29744` and [qualified review](reviews/pr-2458.md) at `7872082f5`.
It adds a different support option for `cb140912` via actual overlapping
portions. If bounds suffice for actual portions and overlap supplies
common material, the distinct-cause and composition premises exclude a
first source of that kind. Gapless extent alone leaves the adjacent
atoms model intact. Under the shared premises of `76b4eaf9`, dependence
conflicts with all existents being spacetime parts. Both tests assign locations by construction. The
interval case assumes an extended simple occupant. Presence by power
would not suffice. Replay `truth context 54352c33-56de-4411-ac5e-7704aacf6dfe`.

The [local follow-up](notes/reuse-audit-2026-12-10.md#16-would-the-proposed-observation-actually-settle-the-issue)
at `376cbceba` passed Lean and the [qualified challenge](notes/foundation-comparison-review.md#preserving-the-reported-parts)
through `f8dd426db`. It grants the proposed middle component and both halves.
It excludes an ungrounded actual left half under the shared assumptions.
The first quarter can still supply all others. A crossing tests a
particular candidate. For general dependence, reopen for a reason
to count parts at every relevant scale or an independent dependence
argument for the remaining components. Otherwise move on. Keep the
particular brute foundation study paused.
The program and lane choices below remain in force.


## New method (binding since 2026-12-14)

The owner asked for a short method that can reach verdicts, to replace the loop documents once adopted. The owner made it binding on 2026-12-14 ([decision](decisions/2026-12-14-01-method-of-investigation-binding.md)).

- [Method](method.md) and [roadmap](roadmap.md). The queue, the verdicts of the current edition and the floor of meaning are in `docs/investigation.json`; the site shows them under `/investigation`. A session that changes a verdict or the queue changes that file.
- [Edition 1](notes/edition-1-floor.md): the floor of acceptance (four items) and the floor of meaning (13 terms, three sound). First attempt: [pilot](notes/pilot-floor.md).
- [Crux 1 pilot](notes/pilot-crux-1.md): brute foundation against necessary foundation is blocked at check 3 after an independent challenge; five tests are named. [Crux 2 first pass](notes/crux-2-first-pass.md): tied or blocked on the same disagreement.
- The method's rules about verdicts are checked in `TruthCore/Logic/MethodCoherence.lean`. Lean found two defects in the first draft, both repaired in the text: incomparable results at checks 5 and 6 allowed a cycle of preferences, and the rule on untested checks needed the proviso that the other answer passes the check.
- Meaning repairs, batch 1: definitions for existence fact, explains and EXISTS_3, with links on ten statements. Not yet independently challenged: EXISTS_3 and the refreshed bundle-audit rows. Batch 2 and the owed lemmas are listed in edition 1.
- Next: write the conditional verdicts for cruxes 1 and 2 (one per result of each untested check); formalise the five check-3 tests; first passes on cruxes 3 and 4.

## Research programs

- **Can a simple necessary foundation be impersonal? ([#2145](https://github.com/moritzbrantner/formal-logos/issues/2145))** The detailed state per destination (divine intellect, will, pure perfections) is the [coordinator handoff of 2026-12-10](https://github.com/moritzbrantner/formal-logos/issues/2145#issuecomment-7591682337), baseline `64012e770`. Vertical work on the cognition family is paused there after about ten angles that did not discriminate. The next lanes are ranked in that comment. **Lane 1 (X1, an abstract value principle as sole foundation) was selected by the owner on 2026-12-11 and is in progress** with its first comparison merged in [#2450](https://github.com/moritzbrantner/formal-logos/pull/2450) on `research/x1-stopping` and further work on `research/foundation-comparison` (see below). Lanes 2–5 wait for the owner; do not start one unasked: (2) bare possibility without value ranking, (3) the Plotinian root as object of desire, (4) a will-recognition bridge, (5) purity consolidation.
- **God-existence checkpoints (epic [#143](https://github.com/moritzbrantner/formal-logos/issues/143)).** The [handoff of 2026-12-05](https://github.com/moritzbrantner/formal-logos/issues/143#issuecomment-7436193963), baseline `4b79d31c1`, names the open discriminators for the borrowing premise (#2316), the contingent-proposition PSR (#2315), the mixed-supply route (#1724) and the assent test (#1732). The follow-ups it lists as pending (#2392–#2398) have since merged through #2397 and #2402. No newer handoff exists for these questions.

### What shows that an exercise borrows the existence it supplies?

The [reviewed](reviews/pr-2452.md) checkpoint in [#2452](https://github.com/moritzbrantner/formal-logos/pull/2452)
for [#2316](https://github.com/moritzbrantner/formal-logos/issues/2316)
includes a [contributor test](notes/contractive-borrowed-power-1378.md#does-loss-of-the-exercise-identify-the-role-of-existence-2316-2026-12-11)
that supports `e25ee66e` given an exercise matching the selected source.
If a supplied exercise loses supply when records using the existence
fact as a contributor are removed, there is a path of supplied
contributions from that fact to the exercise. Treating
each supplied contribution as a weak partial ground is an open premise.
Removing every record mentioning the fact can also disable an exercise
that merely requires an available bearer. The matched cases therefore
leave the constitutive role undecided. The ban on self-support still
needs consistency and strict contribution. The [later comparison](notes/exercise-alternatives.md) tests whether
an alternative route masks an actual borrowing path.

### Preference for a necessary foundation

[Comparison #2453](https://github.com/moritzbrantner/formal-logos/pull/2453)
merged at `fb713fe58` after [independent review](reviews/pr-2453.md).
The [test of substitution](notes/detector-return.md) extends the comparison locally.

Under the [contrastive standard](notes/foundation-preference.md)
`cea9f80e` and `cd3e56a1` connect a strict explanatory advantage
to a defeasible reason to prefer belief in the better account.
Require comparable meanings, an available pair and at least one admitted ranking. Every admitted
ranking must respect each elementary improvement in warranted
coverage, unresolved questions and unsupported posits. Count the
comparison as favoring belief when no admitted ranking leaves the
rival maximal in that pair. The relevance of this rule to belief
and the ordinary analysis and presentation of reasons are explicit
commitments.

In the existence comparison `34ae8b91`, the initial bearer explains
the detector on both accounts. Holding support equal and asking for
further explanations of contingent posits favors the necessary
foundation. The detector itself cannot justify equal support for the
two modal claims. Under their respective stopping rules the accounts
can tie. The sensitivity test `8fca5db0` shows why a cost for the
necessity claim matters. I see a reason to ask why a contingent
bearer exists, while claiming necessity merely to remove the question
provides no evidence. I would withhold an overall preference on the
detector evidence alone. Independent evidence bearing on that very
individual's possible absence could change the decision.

### How can a necessary individual be an actual root?

[Comparison #2454](https://github.com/moritzbrantner/formal-logos/pull/2454)
merged at `50fa9d42c` after [independent review](reviews/pr-2454.md).

The [producer argument](notes/producer-root.md) selects an existence
fact minimal among true ones that are contingent or concern concrete
individuals. Under the six premises of `4610af54` it identifies a
necessary concrete individual. Add `2aa97789`. If an actual necessary
concrete individual has actual concrete grounds, some such ground's
existence must explain its existence along a nonempty path. Minimality
then excludes any such ground for the selected individual (`11ee2bdc`).
Its existence is necessary relative to accessibility. Its lack of a
ground is at the selected world.

I would keep this path premise open. The
[matched models](notes/producer-root.md#what-changes-if-a-contingent-supporter-is-allowed)
preserve the producer premises while disagreeing over a necessary root.
Evidence that a supplier must exist to exercise a power leaves open
whether its existence helps explain the effect. The next test seeks
evidence for a contribution while keeping that supplier present.
The conditional route to GOD_4 (`123c8c5d`) also needs the causal
and grade principles at esse, transfer to perfections, component
exclusion and the full naming rule, among its
[explicit inputs](../specs/producer-root.toml).

### Can a value rule replace an earlier individual?

[Comparison #2455](https://github.com/moritzbrantner/formal-logos/pull/2455)
merged at `21faec30d` after [independent review](reviews/pr-2455.md).

The [ancestry comparison](notes/existence-ancestry.md) isolates the
commitment needed for one route to a necessary concrete individual
(`b19ffd92`). Under agreement of existence facts, factivity at every
world, well-foundedness of reasons here and a contingent existence
fact, it suffices to have a path of one or more reasons here
to each contingent existence fact
from a contingent existence fact or a concrete individual's existence
fact (`a96fb7a4`). The path need not identify a producer.
Add `2aa97789` for a necessary actual root (`d516423a`).

Under the same agreement and conditions on reasons, there must be
a gap in that ancestry if some concrete individual exists here and
each concrete individual present here is absent at some accessible
world. A rule for realizing a whole
population can give reasons of a different kind. But [selection by
value](notes/value-selection.md) has a limit. Suppose one fixed score in a linear
order gives the ranking exactly by strict inequality. Require each
world to realize exactly one undominated candidate and no other, with
every symmetry of the ranking preserving the outcome at that world.
Fix each candidate’s membership across worlds. An individual exists
at a world exactly when it belongs to the realized candidate there.
Then no individual is contingent. On the same existence and
accessibility data, agreement of existence facts now excludes the
contingent existence fact required for the first route. The test applies
equally to personal choice confined to those comparisons.

I would keep ancestry open for a first population. A rule can specify
eligible outcomes and leave the choice among ties to a further act
or draw. This preserves a question about which outcome occurs. The
next test compares a necessary beginning, a brute beginning and a
regress on the same evidence of later production. It should identify
what can discriminate the alternatives at the proposed beginning.

## Coherence and tooling

- [PR #2472](https://github.com/moritzbrantner/formal-logos/pull/2472):
  `scripts/pr_class.py` reads off the diff which review a pull request
  needs ([rule](../AGENTS.md#formalization-verification-and-review-gates),
  owner decision 2026-12-15;
  [classes](agent-operations.md#which-review-a-pull-request-needs)). One
  that changes meaning or judgment fails CI until
  `docs/reviews/pr-NNNN.md` is committed. One that only adds results
  over statements that already exist may merge on green CI. The check
  reads paths and that the review file exists, not the review.

- [Structural search for earlier Lean laws](../scripts/lean-similarity.md)
  merged in [#2451](https://github.com/moritzbrantner/formal-logos/pull/2451).
  The historical `UniformRoleLaw` query surfaced both target laws.
  `IndexedRoleAccount` alone missed both. Check each candidate in Lean.

- Merged since 2026-12-09: the lexicon gate on changed prose (#2417), no new debt and the scout's rule (#2425), committed reviews and `truth reviews` (#2429), the definitional-refutations audit (#2418, #2427), rivals in the corpus's own senses (#2430).
- The reuse check is a blocking gate as of the PR that adds it (it supersedes [#2436](https://github.com/moritzbrantner/formal-logos/pull/2436); [rule](systematic-corpus-loop.md#reuse-review), [decision](decisions/2026-12-11-04-reuse-check-blocking.md)). Open: the TruthLogic library target ([#2437](https://github.com/moritzbrantner/formal-logos/pull/2437)).
- Repository curation, 2026-12-11: the docs map (#2439) is merged. Open: logic first as the standing default ([#2440](https://github.com/moritzbrantner/formal-logos/pull/2440)), script cleanup and preflight gates ([#2441](https://github.com/moritzbrantner/formal-logos/pull/2441)), `AGENTS.md` ordered by topic ([#2442](https://github.com/moritzbrantner/formal-logos/pull/2442)). In progress: shorter, statement-first output for `truth dossier`, `brief` and `context` with one id resolver; classing agent skill files as documentation for the CI impact plan. Shelved: moving the remaining top-level research notes out of `docs/` (blocked by the lexicon, attribution and bundle-audit gates and by Lean comments that cite the paths; an unmerged gate change exists on a local branch).

## Waiting for the owner

- Which #2145 lane follows lane 1.

## Current conclusion on rational assent

For #143 I would affirm the occurrence of present inquiry, count
the episode as real and use faithful designations for questions
about the same individual. I would suspend on the strength of the
present case alone about whether a necessary foundation exists and
whether that source understands. These are separate questions. The
[interactive map](visuals/investigator-assent.html) and
[three decisions](notes/investigator-assent.md#three-premise-decisions)
show why the first answers survive changes in the cost of withholding
while success in tracing ordinary products can leave a brute starting
condition untouched.

The [foundation comparison](notes/foundation-preference.md) gives
a reason to favor necessity at equal support under the contrastive
standard. The [producer proof](notes/producer-root.md) identifies
where a reason for existence must lead. The former needs warrant for
the modal claim and the latter needs substantive principles about
explanation. Combining them as if the first supplied all the premises
of the second would overstate the case.

The local [joint comparison](notes/joint-assent.md) shows why even
favorable answers on each input need a further test. Under its loss
rule separate failures of causal reach and naming add. A conclusion
can also hold outside the argument's premises. One assessment of
the same possibilities must account for both effects. The illustrative
weights give no estimate of the strength of the case.

The best comparison beyond necessity grants the root and a thinking
recipient to both sides. The [source of an exercise](notes/matched-exercise.md)
can supply work through an intermediary. The test leaves open
transmission of being itself. The [intellect comparison](notes/naming-assent.md)
separates producing the thinker from understanding a reason.
Identifying the source with the subject of understanding still needs
support. See the [independent reviews](notes/foundation-comparison-review.md).
The map and these newer comparisons are local on
`research/foundation-comparison`.

### What changes when the argument starts with an actual root?

The [weaker argument](notes/actual-assent.md) reaches `8626f8a5`
with `dc397705` in place of `d516423a` and the same ten further
inputs. Requiring every bearer of the name to persist makes the
two bundles agree wherever that requirement holds. On a fixed
probability assignment to the same interpretations a change of proof
leaves the conclusion's risk unchanged. I would retain the stronger
test for a source that is meant to exist necessarily.

[The comparison of explanations](notes/root-alternation.md)
gives two further ways to reach `d516423a`. One rules out a cycle of
grounds and reasons between roots (`ef53fb5e`) under the other
[conditions on paths](notes/investigator-assent.md#can-a-necessary-root-survive-the-loss-of-the-support-path).
The other excludes a [direct necessitating reason](notes/investigator-assent.md#can-the-recipient-explain-the-source)
from the existence of a recipient to its cause under the pair
restriction `33891bcc`. Separate descent of reasons and grounds
still allows an infinite alternation.

**Graph standing from `8d9f2a503` through `ce178fd2e`.** The placement
check reports substantive conditional derivations for `0ee750ef`,
`1d5904e5`, `3be1ef64`, `9d9c4917`, `9f41becb`, `b3e2a09e` and
`d4bbdb09`. The new inference to `1ec205ed` needs the description
`f70d202f` and recognition rule `5d922417`. Its change from
transcription to proof in the graph leaves those requirements in
place. The comparison `e3e5f9da` has a [connection plan](../corpus/statements/384a3048-53ad-46cd-be32-72c03389df44.json)
because a reason to assent can be present even when the source
lacks intellect. The remaining comparisons are diagnostics. The
Lean build, premise binding, Comparator, NanoDa, application axiom
inspection and clean preflight passed for this work.

## Earlier conclusion on rational assent

On `research/foundation-comparison`, from `5d6bd5768` through `4ffefe04a`.
[Independent reviews](notes/foundation-comparison-review.md) cover
these [comparisons](notes/investigator-assent.md#testing-the-remaining-steps).

* **Affirm the presence of the performed inquiry and use faithful
  designations** under the [stated interpretations](notes/investigator-assent.md#three-premise-decisions).
  The answers survive [every positive suspension cost up to half
  an error](notes/investigator-assent.md#how-much-depends-on-the-price-of-suspension).
  Counting actual performance as evidence while excluding mere
  characterization also supports [being for that bearer](notes/bearer-evidence.md).
  Extending `7067553d` to an entire grades table needs independent
  coverage of the relevant bearers.
* **One gap need not defeat the argument for a necessary individual.**
  With at most one regional exception, [two sources for a single
  target](notes/ancestry-exceptions.md) can suffice. [Losing both
  inputs in separate trials](notes/investigator-assent.md#what-if-both-sources-can-be-traced-through-their-disappearance)
  can instead count against the bound given genuine explanatory
  roles and sourcehood. I would suspend on the common trace alone.
  The [loss test](notes/endpoint-loss.md) cannot identify a necessary
  source in this way. The [modal comparison](notes/detector-return.md)
  leaves open whether every possibility requires a local producer
  and whether another individual could take that role.
* **Do not carry assent to ancestry directly over to belief in God.**
  The [same report](notes/ancestry-transfer.md) can leave the relative
  weight of two causal interpretations unchanged. Even with strong
  support for ancestry, the answer about GOD_4 then depends on prior
  support for the disputed causal role and associated naming in that
  example. I would suspend on this evidence alone.

**Graph standing against `5d6bd5768`.** The placement gate treats
`2eeec085`, `301437b2`, `cc16bc55` and `fed44164` as substantive conditional
derivations. The first weakens universal ancestry. It adds no evidence
for that premise. The route from survival to ordinary determination
(`755e77f3`) registers a strength relation from an open premise.
The other comparisons are diagnostics apart from `2dabeac8`, whose
[connection plan](../corpus/statements/3b9e0cd1-7d85-4586-9a59-be49db259fde.json)
keeps the gap between assent and actual truth explicit.

The [weaker ancestry option](notes/ancestry-exceptions.md) uses `336f7f4b`
and `38751201` together. For `b19ffd92` keep `56f68b40`, `dfee0762` and
`ee4ab504`. For `d516423a` keep `4db4ef5c`, `ef6ba28b` and `2aa97789`.
For `7067553d` retain `0436de86` and `ee4ab504` and supply the
[report conditions](notes/bearer-evidence.md) `db9b0a0a` and `98ab4acd`.
The original routes remain available.

The full Lean build, binding checks, placement, Comparator and NanoDa
passed. The worked applications also compiled and passed axiom inspection.
Clean preflight passed at `2e43195f5` against `2f6bd0324`.

### What the stronger ancestry premises add

[Results](notes/ancestry-exceptions.md#what-each-stronger-premise-adds)
`1f84f9dd`, `a244cec6` and `3251c1f7` are diagnostics on these routes.
The comparison checker confirmed the exact factorization in `b64eecdd`.

If a contingent existence fact occurs, the further requirement concerns
the sources that reach a target. Some eligible target must have a set
of sources that no permitted nonempty removal contains in full.
Ordinary determination covers the case without removals. Conversely,
restoring universal ancestry from the limited rule requires coverage
of the contingent cases in the union of the allowed exception sets.
Both differences are proved in Lean. Only the transmission pair uses
the generic comparison certificate. The other theorem specializes the
arena and the concrete predicate to the same profile.

Two [worked applications](../TruthCore/Results/Explanation/AncestryExceptions/Applications.lean)
limit what the decomposition buys. With even one permitted nonempty
removal, the escaping path already supplies the ordinary mark
(`nonemptyRemoval`). In the one-exception test, any individual can be
the exception. Checking coverage of every possible exception is exactly
as demanding as universal ancestry (`everyCandidate`). The alternative route
weakens ancestry and strengthens transmission. It requires at most one
regional exception and two regional sources reaching a suitable target.

## Next step

The owner paused the particular foundation question on 2026-12-12 to
redesign the investigation method. Keep that study paused. The
unfinished WhyPreference draft in the separate `research/why-preference`
checkout has no standing. The earlier [search](notes/ancestry-search.md)
and [correction](notes/correction-subject.md) results are local on
`research/foundation-comparison`. Do not repeat their tests as new work.
Keep #2145 lanes 2–5 deferred.

### Before sending another assignment

[PR #2459](https://github.com/moritzbrantner/formal-logos/pull/2459)
landed the [assignment check](systematic-corpus-loop.md#check-the-assignment-before-starting).
The [earlier proposals](notes/reuse-audit-2026-12-10.md#12-would-a-fresh-worker-choose-better-work)
and [local exercises](../Scratch/ResearchReview/CheckProposals.lean)
include two rejected reductions and a valid replacement. The
[six new planning runs](notes/research-review-calibration.md#assignment-trial-on-2026-12-12)
tested the instructions. The revised parts proposal supplied a checkable
alternative. All versions rejected the invalid deletion. None of these
training examples changes a premise assessment.

With the local records, `truth synthesis 5cfae543-2b48-4e22-b0e4-9bed38017a23 --compare-premises --json`
now links the `cb140912` input to the local observation test `95e1cce1`
as well as the two published scopes. Reuse that test before claiming
that a crossing settles the general question. For the reasons route,
`truth synthesis e29f44e9-b32c-4816-8f47-ebe1a39ef6b2 --compare-premises --json`
also retrieves `a5d617ae` on the credential challenge to `f56b2ee7`.
The original [replay check](notes/reuse-audit-2026-12-10.md#a-check-before-another-assignment)
was tried on `56f68b40` and `f56b2ee7` at `e49f0ee49`.

### First trial of the revised method

On 2026-12-12 we [tested the first premise](notes/inquiry-presence.md#does-losing-belief-reasons-cost-the-argument-its-first-witness)
of `fc46b7f9` locally on `research/foundation-comparison`.
The [credential comparison](notes/credential-repair.md) shows
how a credential can have reasons with none prior to the instance it
certifies. Under the six stated assumptions, denial of such a witness
leads to contradiction. With excluded middle the witness follows.
The [worked application](../TruthCore/Results/Explanation/InquiryPresence/Doubt.lean)
at `39c2713c5` tests assent, denial and suspension with changing witnesses.
No premise was established. The [reuse audit](notes/reuse-audit-2026-12-10.md#9-what-to-carry-into-the-parent-argument-trial-2026-12-12)
explains which earlier work to retrieve first.

The [episode comparison](notes/direct-root-supply.md#grounding-an-episode-and-causing-its-exercise)
now gives a joint instance of all thirteen inputs and an existing
episode when supply counts as grounding. Under local bearing,
`localBearing` checks the other twelve inputs jointly with `66697f2b`
and applies `867097e2`. The [decision](notes/direct-root-supply.md#what-changes-the-investigators-answer)
turns on credit for the exercise. In this example, requiring source
credit selects exactly the transfer cases. The [response test](notes/response-variation.md)
now shows why a change of value with power retained matters. The
source has to enter the adequate input list under the specified
conditions. The alternative with an enabling role survives. Retire
the input comparison unless independent evidence can distinguish
production from enabling. Both rosters still admit the parent
argument. The [component trial](notes/reuse-audit-2026-12-10.md#14-could-a-worker-use-a-single-proposition-without-repeating-the-work)
also checks `df97b5c9` against the remaining inputs of `fc46b7f9` and
`b4b6c780` in [Lean](../Scratch/ResearchReview/StablePart.lean).
The contingent grounding premise holds vacuously in the original
model. It has a non-vacuous instance in a second exercise where the sum
is absent at an accessible world. Use these cases when evaluating
proposals about `09c6d5f0`. Keep `8361dfab`
distinct. The next comparison needs an independent criterion of
quantitative unity. Observing an unchanged part alone cannot show
that it lacks a capacity. The planning samples and exercises stay local.
This is local conditional work.
Do not count the occurrence route again as an independent discovery.
The particular brute foundation study stays paused. The programs
and lane choices below remain in force.

The [independent reviews](notes/foundation-comparison-review.md#credential-priority-and-assent-in-performed-doubt)
cover the local outcome through `c3c961da9`. Lean checked the worked
application. The two registered diagnostics and their companion
proofs passed Comparator and NanoDa. The strategy alone went into
[PR #2456](https://github.com/moritzbrantner/formal-logos/pull/2456).
The trial findings have no hosted verification. The model test
`cb9fe0e9` is placed. The conditional result `5945b928` is **planned**.
Its [connection plan](../corpus/statements/eddb255b-e6a6-4387-925f-7a9660a6aef5.json)
targets F6. Check actual access and defeat for a basis that lacks a
prior credential before using this as additional warrant.

## Previous comparison of assent and suspension

On `research/foundation-comparison`, from `78aa263f1` through `b4618f0d8`.
[Independent reviews](notes/foundation-comparison-review.md) and
[three premise decisions](notes/investigator-assent.md#three-premise-decisions)
trace the analyst arguments through the
[combined Lean proof](../TruthCore/Results/Logic/InvestigatorAssent/Applications.lean).

* **Affirm concrete presence** (`56f68b40`) in a performed inquiry
  if the inventory includes the actual episode and real existence
  counts as actuality at esse. A replay of the words is insufficient.
* **Use faithful existence facts** (`dfee0762`) for questions about
  the same individual across worlds. A report that agrees here can
  be wrong elsewhere. Transferring explanatory links to the faithful
  designations needs justification of its own.
* **Withhold on universal ancestry** (`a96fb7a4`) from downstream
  success alone. Only a test that can reach a disputed exception
  discriminates in the matched reporting model. See
  [the exact denial and decision thresholds](notes/ancestry-evidence.md).

With excluded middle and [determination](notes/boundary-evidence.md),
these premises lead to a necessary concrete individual by `67e29238`.
A [necessary foundation](notes/foundation-preference.md) can have a
comparative advantage over a brute contingent one under a contrastive
standard. The common detector evidence does not settle their modal claims.
The [supplier comparison](notes/supplier-evidence.md) tests the additional
requirement that actual causes of the same being have a common ancestor.

For a fallible investigator the [assent test](notes/investigator-assent.md)
applies a single body of evidence to the exact premises of
`3072e9df`, their conjunction and GOD_4's existence. Suppose an
incorrect answer costs one, a correct answer zero and suspension
a positive amount at most half. If a common source of failure plus
the remaining premise error probabilities total less than the cost
of suspension, assent beats denial and suspension on each question.
Given the accuracy aim, standard and role and force rules, `92412215`
derives a defeasible reason to believe each, with no contrary force
from that consideration. No independence assumption enters the bound.

These are sufficient conditions for rational preference under that
rule. Their actual application is open. In `c426cd19` reversing the
evidential weights favors denial. Cheap suspension can beat both.
The example gives no evidence that one causal scope deserves higher
weight. The naming premise also needs support. I would suspend on
this route alone until there is an evidential case for the joint bound
or another adequate justification for assent.

The full Lean build, affected binding check, Comparator and NanoDa
passed for the registered results. The combined application was built
and checked for axioms separately. Preflight passed on the same tree
as `63149cfd8` against the tree merged in #2451. The investigation
remains local on `research/foundation-comparison`.

**Graph standing.** In the placement comparison with `78aa263f1`,
`67e29238`, `1777ea96`, `6c890575`, `9c702dab` and `8b048965` provide
substantive conditional derivations. The weaker soundness registration
`05fa2ed1` connects the alternatives. The applications of the foundation
comparison connect through transcriptions to F6, adding no independent
support for F6. The controls are diagnostics. The assent theorem
`92412215` tests the same argument `4fa57ac9`. Its conclusion
`2b155dfb` has a connection plan to `8626f8a5` because the investigator
can have a reason to assent even when the belief is false.
Neither the route's open premises nor classical theism are established.

## Description and simplicity at the previous checkpoint

On `research/foundation-comparison` from `4175ae277` through `a3eff6ca1`.
[Independent reviews](notes/foundation-comparison-review.md) cover
these analyst formulations.

**A necessary root can meet the full description used for naming
and still have parts.** The [mediated argument](notes/direct-root-supply.md)
proves `GodExists` (`3072e9df`) with the named assumptions. Keep
every premise **before** naming. The [description test](notes/whole-description.md)
(`8852e70b`) obtains a necessary actual root satisfying GOD_1.
It is uniquely maximal at esse, causes the being and the represented
perfections the others have and is a component of nothing. For any proposed
predicate the full naming rule now holds exactly when it includes
that individual. It does not exclude other bearers of the name.
Applying GOD_4 remains an additional interpretive commitment.
In the [general argument](../TruthCore/Results/Causality/WholeDescription/Identification/Solution.lean),
adding the naming rule yields a necessary actual concrete GOD_4
(`e947aeb2`). The companion theorem `simple` adds a distinct cause
for each composite and uniqueness of the named individual. It
concludes that everyone so named is simple in that sense.

In the [composite interpretation](notes/shared-origins.md)
(`b137d243`), count local proper parts as components. The same
whole has two components at each world, each replaceable. None is
necessary. Any classification retaining these instances of
composition precludes both the longer description with simplicity and the
combination of full naming with simplicity of everyone so named.
The [worked incompatibility](../TruthCore/Results/Causality/WholeDescription/Applications.lean)
keeps the component assignment fixed. This is a result about an
interpretation with stipulated priority and causal roles.

Under the pre-naming premises, the rule giving each composite a
distinct cause of its being (`ca07cae9`) is equivalent to excluding
the root from the chosen composites **and** satisfying the rule on
composites lacking actuality at esse. In the illustrated assignment
all the composites have that actuality. Using this rule to exclude
the whole needs a reason why its unity requires a distinct cause.
The position that parts receive their being from the whole can
accept the description while rejecting that requirement.
I give the nominal description little weight for simplicity on its
own. A reason why the parts must be prior to the whole in the
relevant sense would change this assessment.

### Two checks on earlier premises

- [The intermediary's exercise](notes/exercise-composition.md)
  supplies a route to causal composition at esse (`e8e45f52`).
  Assume supplied exercises, productive receipt from each giver at
  every relevant occurrence of esse and transfer of productive
  credit to causation. If A gives B being and B gives C being but
  A does not cause C's being, some input to B's contribution lies
  outside esse and receives no productive path from A (`dc389548`).
  It has a derivation using no B contributors. Requiring all such
  inputs on those paths to be at esse rules this out. I see little
  general warrant for that restriction. With excluded middle, it
  suffices for A to reach every such input outside esse by a productive
  path (`009ccdb6`). This allows a separate gift of power from A.
  Even this weaker condition can fail while joint production gives
  A credit without acting through B. The cases assign the roles and
  leave their application to existence open.
- [Value with limited combinations](notes/value-capacity.md)
  supplies `b19ffd92` via `4fa72fe6`. Allow all populations of at most
  k. Keep accurate membership, permissive realization and existence
  through realization. If adding a member when room remains and
  substituting a higher ranked member both improve the outcome, a
  concrete individual with at most k individuals ranked at least as
  high exists throughout. At a designated world, neutrality of equal
  substitutions gives the converse for membership in all maxima.
  Exclusive realization and accessible exchanges of equals give it
  for actual and necessary existence. A joint benefit can overturn
  the substitution test even with the same individual scores.
  Neither a size bound on all possible populations nor agency in
  resolving a tie follows.

The integrated Lean build, affected bindings, Comparator and NanoDa
passed. The reaching results give substantive conditional support
except `53cfa3ea`, which registers a strength comparison
(`registration_bare`). The controls are diagnostics. No premise or whole worldview is
established by these results.

## Local investigations on 2026-12-11

On `research/foundation-comparison`, based on `ca2ae0d42`, the local
[challenge reports](notes/foundation-comparison-review.md) cover the following
findings. This is a local checkpoint. The original X1 checkout is unchanged.

- The [producer argument](notes/abstract-value-foundation.md) reaches
  `b19ffd92` from the six listed premises. Row 12 satisfies all except
  the producer premise `9fbbce8d` while the conclusion fails. Its assigned
  reason leaves the adequacy of the value explanation open.
- [Selection by value](notes/value-selection.md) can require a necessary
  concretum under the shared membership condition. Ranking symmetries
  alone leave room for differing populations. Apply the same restriction
  to a personal chooser relying only on those comparisons. On a single
  scale, requiring exclusive, invariant and permissive realization with
  existence through realization excludes contingent individuals, conflicting
  with the producer argument under coherence.
- For #2316, [PR #2452](https://github.com/moritzbrantner/formal-logos/pull/2452)
  gives [the contributor test](notes/contractive-borrowed-power-1378.md)
  supporting `e25ee66e` upstream of `7ff89ef4`. Losing a derivation after
  removing an input does not by itself distinguish constitution from
  enablement. This concerns actual productive dependence independently
  of how value is ranked.
- The [descent proof](notes/producer-root.md) reaches `d516423a` with
  the additional ground-to-reason condition `2aa97789`. The [combined
  application](notes/producer-transfer.md) reaches `8626f8a5` via grades,
  causal scope, priority, component exclusion and the open naming rule.
  The stronger `da3facd6` is compatible with the starting assumptions
  in one stipulated interpretation. In the other, a necessary actual
  root remains while no individual causes every perfection of the others.

### Joint conclusion

The [weaker ancestry premise](notes/existence-ancestry.md) can replace
necessitation, the producer premise and concreteness of causes in the
descent to `b19ffd92`. It allows a chain with no necessary individual
when well-foundedness is dropped. It reaches `d516423a` with `2aa97789`.
Bare X1 implies the [gap](notes/existence-ancestry.md#what-bare-x1-must-do)
under coherence, factivity and well-foundedness. The gap conflicts with
ancestry under coherence. It is an alternative, without a verdict about
which explanations are adequate.

[Excluding causal returns](notes/perfection-return.md) can supply
transfer `b26c10a0` with preexistence at a universal source and the
stronger rules for grading and causation in every respect. The converse
`3929651c` is a comparison only. One independent conditional entry via
`48574af3` requires the bridge to efficient causes and a prohibition on
mutual efficient causation even across respects. The tier and unbounded
models explain the stakes of the stronger grade rules.

[The applications](../TruthCore/Results/Explanation/ProducerTransfer/Applications.lean)
combine the arguments in Lean. Bottomless grounding is excluded already
at `d516423a`. A contingent root can coexist with that witness until
uniqueness is supplied. The [capacity comparison](notes/producer-transfer.md#keeping-the-causal-assignments-fixed)
tests `beede613` on the same causal table. The existence of a recipient
with intellect and will leaves both attributes of the source undecided
without further bridges. The [classical application](notes/producer-transfer.md#one-application-through-the-full-attribute-package)
retains one witness for `da3facd6` without requiring absence of support
in all worlds. The [naming test](notes/producer-transfer.md#what-does-the-naming-premise-contribute)
shows exactly what the rule demands of a proposed name in each table.
The naming and cognitive premises remain open. No result establishes the
case root.

## Local continuation on 2026-12-12

Evidence through `029358b68`, baseline `77c3aafe0`. Analyst formulations.

- [Local descent](notes/local-descent.md) can replace global factivity and
  well-foundedness in the ancestry proof. It requires truth of all earlier
  existence facts and accessibility among them at one contingent starting
  fact. The [worked proof](../TruthCore/Results/Causality/NamedNecessity/Applications.lean)
  keeps one individual from this descent through causal transfer and
  naming to `6ff7aeda`. It also checks a joint model. The step from a
  maximum to a universal cause and the naming rule remain open.
- [Named necessity](notes/named-necessity.md) separates the actual
  description from existence elsewhere. Grant a named individual,
  an actual concrete root, finite grounding reach from every named
  individual to all actual concreta and excluded middle. Then grounding
  of every contingent actual concretum and necessary existence of a
  concrete GOD_4 imply each other. The return through `42be3799` adds
  no warrant for contingent dependence. Even the nine predicates in the
  control permit the source to be absent elsewhere.
- [Compact ancestry](notes/compact-ancestry.md) gives finite paths from
  roots despite possible infinite chains. Compactness, closed ancestry
  and acyclicity remain assumptions. Coverage of located occupants then
  excludes occupant N2 in an inhabited population. With excluded middle,
  requiring every contingent concretum here to be located makes that
  unlocated root exist at every accessible world. Roothood is local to
  the selected world. A located fundamental field can accept the argument
  through root access and contingent grounding while denying coverage of
  all occupants.
- [Selection inputs](notes/selection-inputs.md) sharpen the X1 comparison.
  Under equal lower sets for maxima and permissive realization, an
  equivariant selector with a fixed input giving a maximal population
  forces exclusive, invariant realization. A symmetric distribution
  can still allow different outcomes. Neither a primitive draw nor a
  primitive decision earns preference from the table alone.

I provisionally favor local descent over global termination for the
existence argument because it tolerates unrelated regresses and keeps
the same witness. This preference concerns the scope sufficient for
the inference. Adequacy of an explanation by a prior individual's
existence remains a separate question. For each contingent existence
fact, `a96fb7a4` requires some nonempty reason path to it starting at
a contingent existence fact or the existence fact of a concrete individual.
That premise alone does not ensure distinctness or truth of every earlier
fact. Local descent supplies truth for the existence facts earlier than
the selected starting fact. The ranking alone cannot meet
that demand merely by specifying which outcomes are maximal.
The two tests of independent inputs and received contributions above
would bear on whether to accept it. No unconditional verdict on God
or on whole rival worldviews follows.

## Description and rival tests on 2026-12-12

Analyst formulations through `6f47b5b30`, baseline `707b08352`.

- [Description before naming](notes/root-description.md) derives
  `f70d202f` without either theological field. The
  [application](../TruthCore/Results/Causality/RootDescription/Applications.lean)
  starts from local descent, a contingent existence fact and the other
  assumptions laid out there. One and the same individual exists here
  and at every accessible world, is the unique actual root here and has
  the eight represented attributes. Under this description, `1230877b`
  proves that `da3facd6` holds exactly when GOD_4 applies to that root
  alone and the signature's attribute field holds there. The naming,
  converse and attribute rules with causal premises and excluded middle
  suffice via `d04c0d70`.
- [Contribution descent](notes/contribution-descent.md) can supply
  `d516423a` with `e3912d37` in place of local descent. Keep agreement
  of existence facts, ancestry, a contingent starting fact and the
  support path premise. Truth of earlier existence facts at one such
  start and a single finite path from an eligible graph source to it
  suffice even with endless branches. The source-free model permits a
  new input at each stage. For transmission with inputs only at sources,
  its rules permit both universal presence and universal absence.
- [Selection and evidence](notes/selection-signal.md) tests two rules
  for realizing tied maxima. With uniform inputs in both tables, the
  public code and population together leave the rules underdetermined.
  A separately recorded signal on a common scale distinguishes them at
  code 1. Neither rule identifies agency. Under existence through
  realization, matching every accessible realization at the selected
  signal in the sense of `8ccc1d31` and sharing an actual concrete
  individual there as in `edafca99` suffice for necessary concrete
  existence. The tables separate these two demands.

I prefer the finite path over termination when tracing a single
contribution. The equivalence with transmission in every solution
supplies no fresh warrant for a source. The regress account can accept
the pattern as primitive. Likewise a primitive impersonal draw and a
personal decision can each implement either selection rule. Evidence
of one bearer across signals of the same value would matter where the
same signal permits the required matches. Neither table establishes
such evidence for the world. The personal interpretation gains its
force from combining priority, necessity and cognitive capacities in
one witness. Its decisive remaining burden here is why a source with
that causal role should have the capacity to understand. The earlier
capacity models keep this open even when the recipient has that capacity.

## The classical conclusion and the source of variation

Local analyst work on 2026-12-12 through `7f3c82cf9`, baseline `7497416f3`.

- [The combined application](../TruthCore/Results/Causality/CompactGrades/Applications.lean)
  proves `da3facd6` conditionally and checks the inputs together. The
  existence step uses `e3912d37`, coherence, ancestry, a contingent
  existence fact and the support path premise. [Compact grades](notes/compact-grades.md)
  supplies `e4e6b0cd` using compact bearers of esse, open strict lower
  sets, acyclicity and possession by the higher individual. An endless
  ascent can coexist with these assumptions. The same test has no
  causes. Universal causation by a maximum, the other causal and
  attribute rules and the identification remain substantive inputs.
- [Joint derivations](notes/joint-existence.md) supply `e3912d37` via
  a derivation of contributors, a mapping to eligible earlier existence
  facts and a restriction of existence inputs to graph sources. Requiring
  enablers as well is stronger. In `a74388e4`, assume full derivation,
  actual resources, preservation of truth across accessible worlds,
  the input restriction and ancestry. Wherever the true effect fails
  at an accessible world, some permitted input outside the designated
  existence facts fails there. This need not be the same input everywhere.
- [Reasons for favouring](notes/abstract-value-foundation.md#what-would-exclude-independent-items)
  can differ from reasons for existence even with the same bearer and
  truth pattern. A necessary bearer with no distinct reason for existence
  in the inclusive sense of `4896e084` excludes independent stand-ins
  for absent inputs under `ce0d4ffa` and `91fec1d2`. These require an
  explanatory role and transfer to existence. Extending the exclusion
  to every bearer adds `ae195465`. Containment still permits powers.

I give the value account credit for explaining a member common to all
maximal populations if the law explains realization and existence tracks
membership. The law leaves the difference between tied populations
unsettled. In a joint derivation, a necessary source can contribute
without accounting for all the variation. A personal and an impersonal
account face the same burden if both claim that the full explanation
guarantees the outcome. An account allowing a primitive non-necessitating
act or draw can reject that guarantee. Evidence that one account can
explain the varying input under a shared standard would change this
assessment. The combined application does not decide the truth of its
metaphysical premises or identify a historical religion.

## From survival to a necessary root

The [retention argument](notes/retained-ground.md) replaces appeal to
a reason for every contingent existence with conditions on which
individuals can survive together. I find it strongest for restricted
variations preserving some actual individuals. Extending it to every
possibility still needs a reason to exclude total replacement and
complete substitution of a dependent's actual grounds. Under direct
common coverage the pair of modal conditions is equivalent to necessity
of the actual root. The [combined application](../TruthCore/Results/Causality/RetainedGround/Applications.lean)
derives the named classical conclusion under explicit additional premises.

- [Causal scope](notes/maximum-causation.md) follows given exclusion,
  composition, connectivity and joining. The connected rival that keeps
  the first two must allow suppliers with disjoint ancestry to share an
  effect. Joint contributions make this a serious option. A ranking
  alone does not settle whether the condition holds for esse.
- [The companion in a tied population](notes/value-companion.md) needs
  realization as an input under the specified restriction in the first
  table. In the larger comparison a varying signal can distinguish
  outcomes under either a personal or an impersonal interpretation.
  Neither gets a comparative advantage from the guarantee alone.
  Evidence about who or what supplies the signal could discriminate.

## Coexistence, cooperation and a reason for selection

[Comparing roots across worlds](notes/root-coexistence.md) supplies a
conditional route to `d516423a` and an application through the classical
attributes. The identity of essence and esse can explain stability of
root status if this identity transfers with the bearer and just one
bearer in act can have it locally. Even then the copied profiles show
that joint possibility is a substantive gap. Local evidence alone
cannot settle the identity of individuals across worlds.

- [Two suppliers](notes/joint-suppliers.md) can each be indispensable
  to delivery of one effect. The argument for joining needs specific
  conditions on which exercises can be isolated, which suffice and
  what remains when two successful sets of exercises are intersected.
  I would keep the joint requirement as a serious alternative until
  there is evidence that each contribution can suffice on its own
  within the permitted variations.
- [A reason for a signal](notes/signal-reason.md) can favour the same
  end while recommending opposite signals as the code changes. The
  preference for including the companion goes beyond the tie. Counting
  it as a reason for the signal requires an extra assignment conditional
on the report. Full
  supply in this example does not guarantee success across worlds.
  The common bearer is already present in both populations. A person
  and a process responsive to the code can meet the same test.

## Common ground, grades and personal agency

[SourceGrades](notes/source-grades.md) gives a route to one actual
ground before any ranking. Given a root, the act and grounding
bridges, composition, connectivity and joining, it grounds every
other actual concrete individual (`b2110fd9`). I would keep this
inference distinct from both the modal and the attribute arguments.
The [new application](../TruthCore/Results/Causality/SourceGrades/Applications.lean)
takes the retention route above to necessary existence. Its modal
conditions still carry the force of that claim under common coverage.

Preexistence and actuality through being give the source every
represented actuality. As a bearer of esse it is maximal if any
strict advantage in being requires a distinguishing actuality
(`a8d9f354`). With no distinct cause of the source and universal
supply, some comparison can meet that rule and exclusion of distinct
causes of maxima exactly when only the source has all the actualities
(`89d07e6a`). The earlier four-role example fails this test. The new
model checks the full argument including the cognitive and naming
premises, using the positive table in `4f787b12`. I give the grade
argument weight for differences in range. An intensity difference
need not appear in a list of capacities.

- [Individuation](notes/root-individuation.md) supplies two alternatives
  to a meeting world. One requires matched constitutive features that
  separate natures. The other requires a common nature for individuals
  without the represented limits. Both need an injective basis of
  identity coinciding with nature at roots. Copies of one complete
  nature description can still differ primitively in these models.
- [Lending](notes/given-power.md) leaves a serious plural rival.
  A supplier's loan can be necessary for a second supplier's power to
  contribute even while the first does not cause the second's esse.
  Under stability of power, the proposed withdrawal rule is equivalent
  to the disputed premise about causes of the holder's esse.
- [Revising a recommendation](notes/signal-reason.md) distinguishes
  programs that track a single bit from programs that must retain
  enough information to distinguish every pair of settings. An
  impersonal program can pass either test. Neither test establishes
  that the source itself assesses the recipient's good.

These are conditional findings. I find no overall priority for a
personal source over the surviving alternatives on these tests alone.
The [independent reviews](notes/foundation-comparison-review.md)
include the exact revisions and objections.

[Comparing actualities across worlds](notes/root-range.md) connects
the supply and individuation arguments. With local perfection and
agreement of the root's acts with the proposed content of its essence,
the same range of realized respects gives matching roots (`72f779fc`).
The reverse proof assumes perfection at the matched roots. The disjoint models
separate matching from identity. Whether an unexercised power counts
as possessing the relevant actuality matters for both arguments.

## Giving a capacity and possessing it

[From grounding to the named root](notes/capacity-modes.md#from-grounding-to-the-named-root)
links the [worked Lean application](../TruthCore/Results/Causality/CapacityModes/FromGrounding.lean)
to the inputs. Descent, common grounding, retention, realized levels
and formal extensions lead through the interpretation premises to a
necessary root with the nine attributes. The application excludes
bottomless actual grounding, a contingent actual root, universal
excess at esse and intellect restricted to matter-form composites.
Each exclusion is conditional on its stage. A one-world model shows
the inputs can hold together. The name alone still fails to settle
the attributes. On the same causal table the material restriction
itself (`5b8f638c`) holds with neither capacity in the source and
fails with both (`Example.contrast`). That restriction tests
intellect alone.

* [Grades](notes/capacity-grades.md). With degree at esse calibrated
  to realized pure levels, the possession and grade rules yield a
  distinguishing actuality (`1e2f29d6` for `8d73ef90`). This could
  be esse itself. Equal peak grades can hide a missing skill.
* [Formal possession](notes/capacity-modes.md). At a perfect actual
  root with an inclusive dictionary (`9df31f3a`) and formal examples
  with recognition rules (`126ca0f5`), compatibility (`6dea36a9`)
  and visibility of gains (`cd05525e`) deliver intellect and will
  (`67763536` for `017befa2`). Holding causal outputs fixed leaves
  both capacities underdetermined without those further requirements.
  Virtual possession excludes formal possession. At perfect roots
  visibility amounts to excluding unexplained absences on the bounded
  family (`aa8b1e11`). I give it no additional weight as a second
  reason for that exclusion.
* [Identity](notes/power-individuation.md). Assume every root here
  lacks the represented limits and each accessible world has such
  a root. With excluded middle, maximality (`ebef6801`), purity
  and the exclusion rule in one admissible family then give each
  root here a match at every successor (`5959f51e` for `c85f8d26`).
  Distinct natures can agree on tested powers. Opposite channels at
  the same trial receiver also fit absence of the represented limits.
* [Reports and the recipient's good](notes/signal-reason.md#when-a-report-repeats-has-the-harm-increased).
  With one fixed unit of weight for inclusion, a repeated report and
  a second episode of suffering can elicit different recommendations.
  A rule using supplied episode identities and weights can match them.
  A relay given the varying priority can also match.

The placement report marks `1e2f29d6` and `5959f51e` substantive
conditional support. The route from `67763536` to the final target
passes through a closed transcription (`transcription_closed`).
It is connected there only and adds no independent warrant for the
final target. The remaining comparisons test the indicated premises.

I retain the conditional argument for a common source. I find no
reason from these tests to move from the ability to produce a thinker
to the source's own understanding without an account of what counts
as the same positive content. The impersonal alternative still owes
an account of genuine apprehension in the recipient. See the
[independent reviews](notes/foundation-comparison-review.md).

## Self-knowledge and inclination at one necessary root

[The worked argument](notes/self-question.md#from-grounding-to-the-same-bearer)
gives an alternative to the formal extension route above.
[Lean](../TruthCore/Results/Causality/SelfQuestion/FromGrounding.lean)
starts with excluded middle, reflexivity, a surviving actual individual
with well-founded ancestry at each accessible world, and retention
of some actual ground for surviving dependents. It uses the existence
and esse-to-ground bridges, connectivity, composition and convergence.
The grade and structural premises yield a unique maximum to which
the naming premise applies. Only then does the proof use the
psychological premises. The resulting description includes the nine
attributes and the same conditional exclusions as the preceding route.

* [The question about the source](notes/self-question.md). One pure
  determination present at a participant can supply the needed instance
  at its efficient total source given `191395d0`. Knowing the recipient's
  dependence can leave self-knowledge open. Considering both sides of
  a question about oneself gives access to a correct answer under the
  opposed truth conditions. It leaves the cognitive basis open.
* [Inclination](notes/appraisal-inclination.md). With matched endpoints
  and no reversal, a strict preference anywhere in the comparison is
  equivalent to preference for rest. This route to will also assumes
  intellect, appraisal at the designated form and recognition of the
  inclination as will. The joint example realizes all inputs in one
  world. A comparison retains the name, intellect, self-knowledge
  and judgments of adequacy. With equal ranking, the example's will
  predicate fails at the source, as does the full description.
* [Root identity](notes/inner-individuation.md). With outward powers fixed in the alternating model, the stipulated natures differ in which objects a single actual operation concerns. This difference survives erasing bearer, operation and exercise names and repetitions from each world's collection of object sets. On that table no choice of exercise indices satisfies both shared exercise (487cca9b) and token individuation (256dda95). The boundaries of an exercise and the link from actual operations to nature still need justification.
* [X1](notes/episode-correction.md). Withdrawing a report that supported
  continuity can reveal a prior report of relief, another report of pain
  or a blank. With the stipulated weights a person and a procedure can
  agree on the recommendation. Actual correction under `CORRECTION_3`
  needs one subject to replace its endorsements and a real break
  somewhere in the interval. Apprehension by the source stays open.

The placement check reports substantive conditional support from
`1ef1cd13` for `d516423a`, `7baa9e86` for `d41af47e`, `9f67ce0b`
for `00d02e10` and `38639f60` for `66aecdd7`. The projection
`b9f5b28a` registers a strength relation (`registration_bare`)
and carries no independent support. The remaining comparisons test
the premises. The worked composition adds no establishment claim.

I retain the conditional case for a common source. Self-directed
questioning has force once the subject can take itself as an object.
Evidence about an effect alone need not supply that access. Likewise
the distinction between more and less fitting responses supports an
appraisal without settling whether anything matters to the thinker.
The impersonal proposal still owes an account of the recipient's
understanding. The contemplative alternative grants understanding
while denying an inclination. These are different challenges to the
argument. [Independent reviews](notes/foundation-comparison-review.md)
record the scope corrections and the conditions for revisiting them.

## Replacement, exercise and self-knowledge

On `research/foundation-comparison` through `4c7b05d00`, the
[reviewed results](notes/foundation-comparison-review.md) extend the
preceding comparison. The following support is conditional.

* [Replacement](notes/root-replacement.md). With one actual root,
  excluded middle, subtraction here (`022a9a8e`), supply (`a2f4b6f0`)
  and reflection (`bba0b10d`) in accessible populations without
  newcomers, that individual exists throughout (`68b83e12` for
  `d516423a`). Its role elsewhere with newcomers remains open.
  Compact sets of worlds of absence and open presence of outsiders
  turn avoidance of each finite list into subtraction (`bee6a6e8`).
  Under those topological conditions, uniqueness, supply and reflection,
  a possible loss forces a finite disjunction of new occupants
  (`7d139bae`). Neither particular replacement need be compulsory.
  The [worked example](../TruthCore/Results/Causality/RootReplacement/Applications.lean)
  carries one witness through shared start and retention to the
  classical description using the earlier grounding and attribute
  assumptions. It has no outsiders. Giving and cognition are local.
* [Stable exercise](notes/stable-exercise.md). Fixed powers and trials
  can coexist with different groupings by changing which tokens
  occur, keeping each token's objects fixed. This violates shared
  exercise. With inventory, trials, simplicity, intrinsic realization,
  token identity and shared exercise, pair recording (`2eee0ea0`)
  is equivalent to exercising every diagonal capacity. The alternative
  route uses recurrence of occupied indices (`857c1ca3`, `76f8eff8`).
* [Sustained attention](notes/sustained-attention.md). For the same
  assigned outcome, undominated exercise including preference under
  some admitted assessment and loss on other criteria under every
  admitted assessment entail strict preference (`a4be59b3` for
  `b4351980`). A sole available operation defeats loss if an assessment
  is admitted. Observing only one operation does not suffice.
  Direct conformity with indifferent preference fits the same exercise
  table under a different standard. Fit leaves motivation open.
* [Giver access](notes/giver-access.md). Result `5ded0875` for
  `00d02e10` takes `8bc0c8d1`, `191395d0`, `44e39691` and grounded
  access to restrictions that isolate at most one candidate across
  the whole domain (`721c403d`), fidelity (`d3d9cd29`), integration
  (`67e8878d`) and reference (`bbc437f6`). Uniqueness among actual
  givers cannot supply this discrimination. Descriptive self-knowledge
  leaves first-person recognition and knowledge of independence open.

The positive routes above have substantive conditional support.
`add685e2` registers a strength relation (`registration_bare`) and
`ff98100c` returns to its input (`loop_back`). Neither adds warrant.
The controls test scope. The argument still needs a reason to rule
out a required role with substitutable occupants. The infinite
exchange model shows how each finite exclusion can work while joint
exclusion fails. A reason that admissible limits preserve habitation
would change that assessment. I give more weight to an account on
which a source identifies its own contribution when it must distinguish
it from substitutes. Explaining receipt alone leaves that distinction
open. Valuing the good possessed remains a further question even for
a source that knows itself.

## Can actual roots take turns?

[Finite coverage](notes/root-panel.md) supplies a route to `d516423a`
that does not require uniqueness. Assume actuality is accessible
(`2b20b5af`) and that each pair of accessible concrete populations
contains a common accessible population (`09e9333a`). This already
supplies subtraction (`82f2ced3`). Under those assumptions a finite
list of actual roots meeting every accessible population with no
newcomer is equivalent to some actual root existing throughout
(`8bb2e3f6`, `bbb1099d`). It can acquire a ground elsewhere.

With root supply and reflection in populations with no newcomers,
one accessible world retaining only finitely many actual roots
suffices for the list (`adca4b2c`). Under the same supply and
reflection, reflexivity and amalgamation, denying a necessary actual
root has a precise consequence. At each accessible world infinitely
many of the actual roots exist. For each finite list of actual roots
some accessible world omits them all. No accessible world omits all
actual roots. The populations of natural
numbers from n onward realize this alternative (`18e7495b`).
An actual bound on roles would still need a limit on their bearers
and a reason the others could be absent together.

## Does directing an operation identify the giver?

[End setting](notes/end-setting.md) distinguishes authority from
matching a verdict. The verdict matches each giver across assignments
and executors (`298dc2a1`). Two trials distinguish each giver from
every other candidate (`90e29bce`). Together these premises already
imply uniqueness wherever there is a giver. Grounded apprehension
of the true restrictions for an executor (`c2019cb2`) then supplies
`721c403d` (`a7cba7fd`). With the recipient, preservation, purity,
integration and reference premises of the giver argument, the
selected descriptions suffice for `00d02e10` (`0e160dca`). This
avoids general fidelity. The example allowing a false restriction
elsewhere tests the primitive predicates. It would be unavailable
if cognitive grounding implied truth.

For any fixed rule taking only executor and verdict as inputs, the
coarse trials in `e9467abd` give the same records with different
setters while holding the giver fixed. No direct channel from the
setter to the effect exists here. The richer trials allow identification
by description. A subject may still lack an answer to “Am I that
source?” An account based on following instructions remains viable.
I would give the identification argument more weight if the giver's
own understanding had to correct a misattribution of authority even
when downstream performance stayed fixed.

## A necessary ground when some suppliers can disappear

The [compactness argument](notes/compact-suppliers.md) puts a topology
on the individuals. It shares the premise about combining absences
with the finite list argument. It needs an accessible world and
closed accessible concrete populations. Each compact set meeting
every such population then contains a member present throughout
(`ef46e1a4`). Use this first with the actual population under overlap
and compactness, then with the actual concrete grounds of a necessary
actual dependent under retention and compactness of those grounds.
This gives a necessary actual concrete individual (`4f407f13`) and a
necessary supplier for each such dependent (`e874f6d2`). Excluded
middle and well-foundedness restricted to the specified necessary
endpoints give a necessary actual root (`ab94af43`).

In `e2ff6c87` the limit of the suppliers can be the recipient.
The whole population is compact yet each supplier can be absent.
When the recipient is zero and the extra point supplies it, a
necessary supplier coexists with contingent ones. Requiring every
supplier to be necessary (`84751fc2`) is strictly stronger
(`f9285315`, `4f082617`). I favor the weaker demand where identity
depends on one particular origin. A replaceable service gives no
such reason. Applying either route generally still needs grounds for
combining absences. A reason that limits of actual direct suppliers
remain suppliers would specifically help the second route.

The [worked application](../TruthCore/Results/Causality/CompactSuppliers/Applications.lean)
`named` reaches `GodExists` through `bf674f5f`. It keeps the
additional premises of `123c8c5d` on act and existence, grades,
priority, causation and grounding, transfer of perfections, exclusion
of components and naming. The paired models test the reasoning to
a root. A separate [joint interpretation](../TruthCore/Results/Causality/CompactSuppliers/Joint.lean)
checks all the inputs to `named` together. Four roles exist at the
base and only the source and recipient at the other world. The
recipient has a necessary and a contingent actual supplier. The
interpretation assigns the name to the source alone. This checks
compatibility with the weaker supplier condition and gives no
independent warrant for that assignment.

On `research/foundation-comparison` through `3ca737e94`, these
[reviewed comparisons](notes/foundation-comparison-review.md) have
passed binding, Comparator and NanoDa. The new reaching results
provide substantive conditional support except `f9285315`, which
registers a strength relation (`registration_bare`). The controls are
diagnostics. The two routes to a necessary actual root share the
amalgamation premise. Their agreement adds no separate reason for it.
No claim of establishment follows.

## Can a root persist through a change of suppliers?

On `research/foundation-comparison`, baseline `c2d2ab0d3`. Analyst
reconstructions for #143. [Independent reviews](notes/foundation-comparison-review.md).

- [Population paths](notes/population-paths.md) give a direct route
  (`d3654fe1`) to a necessary actual root (`d516423a`). Assume actual
  reflexivity, exactly one concrete root per accessible world, a path
  of inclusions between any two accessible populations (`10e44618`)
  and preservation of root status under enlargement (`3fe4673c`).
  At a downward step the smaller population's root remains a root
  in the larger one. Uniqueness there fixes the same individual.
  Taking paths directly permits pairs with no common smaller or larger
  population. Using `3e2fd212` to derive paths reintroduces the common
  subpopulation premise `09e9333a`.
- [Population requirements](notes/population-requirements.md) test
  `09e9333a`. In each intersection, can each compulsory requirement
  be met inside some part satisfying its triggered requirements?
  These parts may differ. Their union works for all the requirements.
  This suffices if admissible parts of accessible populations contain
  accessible populations. It is necessary if all accessible populations
  obey the rules. With the rules drawn from actual grounds, directedness
  given an actual root already requires a unique direct actual concrete
  ground for every other actual concretum.
- [Supplier records](notes/supplier-records.md) give `c137c07b` via
  `e73921cb` from compact actual population, agreement between exercise
  and direct grounding, relative closedness and finite coverage. Given
  a successor and `09e9333a`, require closed accessible populations.
  With overlap, finding a topology also making the actual population
  compact is equivalent to `b19ffd92`. With retention, finding one
  making the relevant supplier sets compact is equivalent to
  `fd70e443`. For each necessary actual concretum with an actual
  concrete ground, some such ground must exist throughout.
  Both converses use the same topology generated by absences.

The [joint example](notes/population-paths.md#a-necessary-root-with-changing-suppliers)
uses the same recipient with two intermediaries. Both are present
here. Either can be the sole intermediary elsewhere. The population
rules drawn from actual grounds are sound and meet the survival
test. Directedness, thinning and joint absence all fail. The path
argument gives a necessary actual root although no actual direct
ground of that recipient exists throughout. Checking the path premises
in the example already exhibits the common source. This separates
the premises without giving independent evidence for the conclusion.

I prefer the path argument where additions are compatible before
removals and root status is essential to its bearer. Neither premise
follows from continued service to one recipient. In the separate
exchange case, incompatible providers can replace one another if
receipt matters to identity but the provider can vary. The
account needs a reason for exclusion and for preserving the recipient
across that change. I would revise the comparison given
independent evidence for either constraint on existential supply.
Compactness adds weight only to the extent that the topology and
its relation to actual contributions have independent support.
None of these arguments by itself identifies a root as God.

## Can the giver recognize itself?

[Self-location](notes/self-location.md) supplies descriptive access
`721c403d` from direction, a comparison protocol, isolation and
grounded reading of the results (`3a73b930`). Even with descriptive
NOESIS_2, a source and delegate can share the uncentered descriptions
and both answers to whether the end changed in their own comparisons.
Under the protocol and isolation, knowing everyone whose instruction
changed in each of one's comparisons permits exact classification.
That richer information, actual apprehension of the conjunction and
the step to intellect remain distinct. The giver's transfer and
recognition obligations stay open. Successful execution alone gives
little reason to demand that the source correct an error about its
own authority. An impersonal supplier can still leave cognition to
the recipient.

Through `1ef458af2`, the new results reaching the root supply
substantive conditional derivations except `8f32831f`. That restriction
of stability is a single application (`transcription_self`). It adds
no warrant for upward persistence. The controls are diagnostics.
No establishment follows.

The local checkpoint on `research/foundation-comparison` at
`fedf57593` passed preflight against `ca2ae0d42`. The integrated
Lean build, affected bindings, Comparator and NanoDa passed for
these results. The worked example `alternatingPaths` was checked
in the Lean build. It has no separate result record.

## Can a necessary source act through intermediaries?

Analyst comparisons on `research/foundation-comparison` from
`fedf57593` through `8b69b409c`. [Independent reviews](notes/foundation-comparison-review.md).

The [argument through intermediaries](notes/direct-root-supply.md)
reaches `GodExists` (`3072e9df`). For each distinct cause of an
actual concrete individual's existence it requires a nonempty finite
path of actual concrete grounds from that cause to that individual
(`ba3f021c`). This replaces the single edge `cb1cdea9` in `bf674f5f`.
Taking paths as edges preserves exactly the roots. Keep a necessary
actual root, excluded middle, the direct rule for simple priority,
existence to actuality, ascent to a maximum, the maximum's causal
scope, actuality through being, transfer of perfections, exclusion
of component status and the naming rule.

Under the direct package each necessary actual concrete individual
with an actual concrete ground has one that exists throughout the
accessible worlds (`fd70e443`, by `f24293d0`).
It cannot hold in the [alternating example](notes/population-paths.md#a-necessary-root-with-changing-suppliers).
In that same example the source can supply the recipient through the
two intermediaries. The path argument then works (`7479bde1`).
This assignment names the source and has nontransitive simple priority.
Requiring each distinct existential cause to be simply prior
(`b50fb858`) would restore the direct rule given `86efed1a`.
The second assignment lets both correspondences use paths.
Restrict causal credit to immediate suppliers instead and the maximum
fails to cause the recipient. The naming conditional can then hold
with nobody named. No assignment establishes that the name applies.

I favor the mediated reading when the source supplies the very power
exercised in this effect. A source could also sustain an agent whose
contribution varies while the agent continues to exist. The second
account gives a concrete reason to resist extending causal credit
along every chain. The path premise goes from cause to chain. To infer
causation from a chain would require a further premise.

[Contribution amid alternatives](notes/exercise-alternatives.md)
extends [#2452](https://github.com/moritzbrantner/formal-logos/pull/2452).
Tracing a mark from the bearer's existence through supplied contributors
can detect a contribution in an exercised record even when deleting
it leaves another derivation intact. For each pair of labels, forced
transmission is equivalent to weak partial ground in every consistent
presentation exporting all such steps (`2322a02b`). For `e25ee66e`,
`c6c32d21` replaces loss with `40a50663` and keeps the match and
export assumptions. Feedback can prevent isolation by deletion.
This test traces contributions between facts in the selected records.
It cannot by itself identify who exercised a power or assign causal
credit to a bearer. The argument against self-support still takes
consistency and strict contribution.

## What can the rivals retain?

- [Shared origins](notes/shared-origins.md) reach `d516423a` with
  actual reflexivity, local existence and uniqueness of a root and
  paths through shared dependents (`8b3de198`). Each step starts
  with a common recipient grounded on both sides admitting descent
  on the first. Each shared individual grounded on either side must
  have some first-side ground present on the second. Its activity
  there can change. Direct coverage at **both** worlds and the
  starting condition make either pair test equivalent to sharing a
  root. The original two-world composite of #1097 lacks a shared
  dependent. With intermediate populations the same whole can meet
  even the active test while every proper part can be absent.
  The local order is relabeled. The explicit fusion and supplementation
  certificate covers the original example. The identity of a recipient
  across changes in its very source of existence remains a premise.
- [Tied populations](notes/value-overlap.md) can have a common
  concrete member (`c6e6b789`) if existence tracks permissive
  realization, maxima dominate all beaten candidates, intersections
  are feasible, strict gains persist, each maximum has a concrete
  member and one has finitely many. Under monotone binary ranking
  on all subsets with a finite success and empty failure, preserving
  gains already means that success consists in including a specific
  nonempty finite set (`08a7f9d8`). I give this little independent
  weight where either of two substitutes achieves the full good.
  A case for the further worth of the second individual and feasible
  combinations could change that judgment. Personal and impersonal
  accounts using these same comparisons face the same burden.

The reaching results give substantive conditional support except
`61a5f0fd` and `eb1bfb64`, which register strength comparisons
(`registration_bare`), and `f24293d0` (`loop_back`). The latter
uses the necessary root, so returning through `fd70e443` cannot
support that root independently. The controls are diagnostics.
The integrated build, affected bindings, Comparator and NanoDa
passed. Neither the premises nor the case root are established.
