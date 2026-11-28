# Evidential merit versus preference-independent authority (#930)

Question: does warranted evidence give someone a pro tanto reason to correct a
factual belief even when they are indifferent to accuracy? Target:
STMT-THERE-ARE-PREFERENCE-INDEPENDENT-EPISTEMIC-REASONS (`2ca463c2`), under
its exact paraphrase (pro tanto, not overriding; no agent-neutrality or
factivity). Analyst formulations; attribution deferred. Spec:
`specs/epistemic-authority.toml`; Lean: `TruthCore/Logic/EpistemicAuthority.lean`,
`TruthCore/Results/Logic/EpistemicAuthority/Solution.lean`. [Research record](../../corpus/attempts/424fad71-de10-4044-aac0-ab3f2bcb680b.json)

The batch retains six theorem declarations and four corpus result registrations.
The two lemmas concluding the target remain in Lean with their frozen types;
their direct graph registrations are deferred because their sense-bridge
annotations were invalid. The four registered results concern the goal-relative
exclusion, the concession for aiming subjects, the inconsistent bundle and the
finite controls. The two target routes are registered in decomposed form since
#1376, each with an explicit transfer premise relating the ordinary-role and
preference-independent senses ([sense repair](#sense-repair-and-registered-routes-1376)).

## What the existing results already give, and where the rival escapes

- `Boundary` (`goalRelative` frame) already shows thin F6, consideration
  presentation and the ordinary-role definition jointly satisfiable with no
  preference-independent reason. The existing premises do not exclude the
  goal-relative rival; only the bare `PreferenceIndependentDefinition`
  (a transcription route, `EP-ROLE-INDEPENDENT-FROM-THIN`) does.
- The accuracy certificates (`EpistemicAccuracy`, `Statewise.dominance`) are
  algebra over a chosen score. They show that a distortion has an avoidable
  accuracy cost, even statewise for incoherent pairs. They bind only a subject
  for whom that cost is a reason; the goal-relative rival accepts every
  identity and denies the normative step. Accuracy dominance therefore does
  not by itself bind an accuracy-indifferent profile.
- The nihilism retorsion bites assertion and argument, i.e. agents already
  taking a correctness aim. An indifferent subject who neither argues nor
  asserts about the question is untouched; and a goal-relativist who argues
  for goal-relativism concedes reasons only relative to their own aim.

## Formal structure and registration boundary

- `authorityFromAnswerability` (retained lemma; direct registration deferred):
  `ActualForceConcession f`,
  `BeliefAnswerability f` ⊢ `SomePreferenceIndependentReason f`. The rival
  grants the concession (an accuracy-valuing subject with favoring evidence)
  and denies answerability (`concessionFromGoalRelative` checks the grant:
  goal-relative force plus an ordinary belief reason of a subject whose actual
  preference has the aim yields the concession). Within this vocabulary and
  given the concession, the dispute sits in that bridge; the
  `PreferenceIndependentDefinition` route and reflective or disjunctive
  goal-relative accounts remain open.
- `goalRelativeExcludesAuthority`: `GoalRelativeForce f aims`,
  `IndifferenceAvailable f aims` ⊢ `NoPreferenceIndependentReason f`. With the
  previous theorem, `authorityRivalBundleInconsistent` checks that concession,
  answerability, the goal-relative account and an indifference alternative
  cannot all hold in one frame; it does not settle which member to reject.
- `constitutiveAimAuthority` (retained lemma; direct registration deferred):
  F6, presentation, ordinary definition (composed
  through the existing `ordinaryFromThin`), `GoalRelativeForce f aims`,
  `ConstitutiveAim f aims` ⊢ target. In Lean `ConstitutiveAim` is only
  `∀ d, aims d`; neither its constitutive origin nor a distinction from desire
  is encoded. It secures the target by excluding indifferent profiles from the
  comparison class, not by giving an indifferent subject a reason, so it is no support for
  the indifference case. The dispute moves to whether indifference profiles
  belong to believers.
- `controls`: `goalRelative` satisfies F6, presentation, ordinary definition,
  concession, goal-relative force and indifference without answerability or
  the target; `indifferentAgent` (same evidence, actual preference comfort)
  has an ordinary reason with no actual force; `forceless` has answerability
  without concession; `independent` has both and the target; `independent`
  with the accuracy aim and with `allAim` are omission controls for the two
  premises of `goalRelativeExcludesAuthority`, the latter also a nonvacuity
  witness for the constitutive-aim argument.

`BeliefAnswerability` is a universal-conditional form of the target's
invariance clause: low inferential distance, and stronger than needed, since it
also covers non-ordinary considerations. The encoding can still fail (the
`goalRelative` and `forceless` controls). The structural finding is the
location of the dispute, not a new support for the target.

## Warrant for the answerability bridge

For: (1) transparency of doxastic deliberation: deliberating whether to
believe p gives way to whether p, and desire for accuracy does not enter as a
further premise; (2) the wrong-kind-of-reasons distinction: incentives to
believe p seem reasons to want or cause the belief, not reasons for it, and an
instrumentalist must explain why accuracy-incentives are of the right kind
while comfort-incentives are not; (3) Kelly-style anti-instrumentalism: a
subject indifferent to a trivial question (the tile count) still believes
against the evidence irrationally, and the criticism does not wait on their
goals; (4) the reversal test in the #930 note: evidence's direction does not
flip with wishes.

Against: (1) the instrumentalist reply that the criticism in (3) is
attributive (bad as a belief) without being a reason for the subject: a
standard of correctness is not thereby authority (the knife/chess point);
(2) deliberative transparency is psychological, compatible with reasons that
only exist given an aim; (3) the constitutive-aim reply is either too weak
(an aim compatible with indifference to particular questions) or restates the
norm; (4) "indifferent believer" cases may simply be agents without the
relevant reasons, which the rival accepts as the cost.

## Provisional judgment (coordinator grade)

`2ca463c2` under its exact paraphrase: **underdetermined**. No checked result
discriminates answerability from goal-relative force; the controls show the
frame cannot. Thin, contested considerations in favor: the wrong-kind-of-
reasons distinction and indifferent-believer criticism. Standard instrumentalist
replies: wrong-kind reasons are those that do not serve the aim, and the
criticism of an indifferent believer is attributive (bad as a belief) without
being a reason for that subject. Strongest surviving objection: that
attributive-versus-reason-giving distinction. Strengthen: an argument that the
rival cannot draw the right-kind/wrong-kind boundary without a
preference-independent standard of what belief answers to. Weaken or reverse:
a goal-relative account (reflective or disjunctive aims) that explains
wrong-kind reasons and indifferent-believer criticism without
preference-independent authority. The constitutive-aim argument does not count
as support for the indifference case.

## Connection plan (unconnected)

The typed `connection_plan` on the target (#1376) names `STMT-GOD-EXISTS`
through the open #933 normative-convergence bridge, and mentions the
premise-assessment alternative below.

None of these results reaches the root. Proposed bridge: the case's premise
assessments, its acceptance or rejection of a root-route premise, are governed
by the same evidential considerations as factual belief; if those
considerations carry preference-independent pro tanto force, the assessments
are not mere preference. Missing record: a statement linking belief-answerable
reasons to the acceptance attitude used by the case's premise-assessment
policy. Blocker: no root-route statement currently represents the assessment
attitude or its normative status, and acceptance in the case may be a
practical commitment rather than a belief; the bridge must not become an ontic
principle of sufficient reason (#756) or an inference to God.

Next discriminating step: formalize the right-kind/wrong-kind boundary
(incentive versus evidence) as frame data and test whether a goal-relative
account can classify comfort incentives as wrong-kind without answerability.

## Deferred target registrations (PR #1374 review)

Restoration is tracked in [#1376](https://github.com/moritzbrantner/truth-core/issues/1376).

At head `6aac309f`, the two target arguments declared their conclusion as sense
bridges. Their conclusion is an existential of `IndependentInstance`, not a
proposition relating the registered senses, so those annotations were not
justified by the proofs. The two arguments, their inference/result records
and their Comparator configurations are deferred. Their owning spec entries
are removed; all six Lean theorem declarations, proof bodies and frozen types,
all nine new statements and all three new definitions remain.

The retained lemmas are
`TruthCore.Results.Logic.EpistemicAuthority.authorityFromAnswerability` and
`TruthCore.Results.Logic.EpistemicAuthority.constitutiveAimAuthority` in
`TruthCore/Results/Logic/EpistemicAuthority/Solution.lean`, with their frozen
types in `TruthCore/Results/Logic/EpistemicAuthority/Challenge.lean`.
`authorityRivalBundleInconsistent` and the controls still reuse the first lemma
as a Lean dependency. The direct target registrations are not required for
those compositions.

These identities are reserved for restoring the deferred registrations:

| Route | Argument | Inference | Result |
|---|---|---|---|
| Actual force and answerability | `a6997c59-a25b-4fbd-ac03-f9648aa6837e` | `ec7430c3-43bb-4707-9c8f-d0d901b96f23` | `d3edec46-831e-49df-a4e0-7a77436d478b` |
| Universal aim satisfaction | `1ce421e8-2e2b-4e3a-9272-aee4ab43b7e7` | `b05690f0-0d4d-4ab7-9b8d-13db50776ab9` | `a18b54bf-3a52-48ba-b605-1e1160ddd8f9` |

Their former Comparator paths are
`results/d3edec46-831e-49df-a4e0-7a77436d478b/comparator.json` and
`results/a18b54bf-3a52-48ba-b605-1e1160ddd8f9/comparator.json`.
The argument, inference and result records use the corresponding UUID-named
JSON paths under `corpus/arguments/`, `corpus/inferences/` and `corpus/results/`.

At reviewed head `6aac309f` the shared registration problem was that the
target links the comparison `Frame`, ordinary role and independent role as
senses 1, 2 and 3 of disambiguation `339c6bf8`, while `Frame` is the shared
vocabulary of every premise. The profile definition was then linked by 12
arguments and 22 statements; apart from the disambiguation, the sense-1 uuid
occurred only in the legacy allowlist entries for
`EP-ROLE-INDEPENDENT-FROM-THIN`, `EP-ROLE-INDEPENDENT-STRENGTHENS-ORDINARY`,
`EP-ROLE-NAMED-DEFINITION-ELIMINATION` and `EP-ROLE-ORDINARY-FROM-THIN`, and no
argument declared sense 1 through `term_senses`.

## Sense repair and registered routes (#1376)

**Classification.** Sense `_1` (`4a484c8b`, `Frame`) is retired, not deleted
or renumbered: the entry keeps its uuid, label, definition and declaration and
states its category, reason and reference in the new `retired` field
(docs/corpus-model.md, "Retired senses";
[decision](../decisions/2026-11-28-01-retired-senses.md)). `Frame` is the dictionary in which the thin, ordinary-role and
preference-independent existentials are all stated, so it is not a meaning of
"there are epistemic reasons". Statements keep linking the profile definition
as their vocabulary; that link is no longer a use of the term. The three
meanings stay distinct senses `_2`, `_3` and `_4`. The legacy allowlist shrinks:
`EP-ROLE-ORDINARY-FROM-THIN` and `EP-ROLE-NAMED-DEFINITION-ELIMINATION` no
longer mix senses, and the other two entries lose sense 1. No bridge, exemption
or allowlist entry was added, and the checker gained the retirement rules
(`truth/tests/retired_senses.rs`).

**Bridges.** The passage from the ordinary-role sense to the
preference-independent sense is a premise whose own type relates the two
senses (`TruthCore/Logic/EpistemicAuthorityTransfer.lean`):

- `ActualForceTransfer`, the issue's first candidate boundary: an ordinary-role
  belief reason with force at the actual preference has force at every supplied
  preference. `answerabilityTransfer` derives it from `BeliefAnswerability`
  alone, which is the strong version (registered `strengthens`; the
  `mixedForce` control has the transfer without answerability).
- `OrdinaryTransfer`, the conclusion of the second candidate boundary:
  `constitutiveAimTransfer` derives it from `GoalRelativeForce` and
  `ConstitutiveAim`, keeping both.
- `GoalRelativeIndependenceCriterion`: under `GoalRelativeForce`, an instance is
  preference independent exactly when it is an ordinary-role instance and every
  supplied preference satisfies the aim (`goalRelativeIndependence`).

These three bridge arguments declare their conclusions as conclusion-role
bridges; each conclusion relates the two senses pointwise. None relates `Frame`
to a meaning.

**Routes.** `authorityFromActualForceTransfer` (concession and restricted
transfer) and `authorityFromOrdinaryTransfer` (an ordinary-role reason and the
unrestricted transfer) conclude the target, each declaring its transfer premise
as the premise-role bridge. With the bridge arguments, and with
`EP-ROLE-ORDINARY-FROM-THIN` for the ordinary-role reason, they register the
routes of the two retained lemmas through the same inputs, the first with the
weaker transfer in place of answerability. The reserved identities in the table
above stay unregistered: the direct lemmas' premise lists contain no statement
whose type relates the two senses. `transferControls` separates every premise
of the new arguments and gives nonvacuity witnesses for both routes.

**Existing arguments.** With the ordinary-role and preference-independent
definitions now linked where their constants occur (#1375), the goal-relative
exclusion argument passes from the ordinary-role premise to the
preference-independent conclusion. It declares `GoalRelativeForce` as its
premise-role bridge. That premise fixes the force clause, the only clause
separating the two senses, in terms of the ordinary role, and
`goalRelativeIndependence` derives the explicit criterion from it alone. This
is the one bridge whose own type does not mention `IndependentInstance`; it is
recorded here for review. The finite controls argument is marked a
sense-mixing control: its first two frames have ordinary-role reasons without a
preference-independent one.

**Link audit after retirement.** Once the profile link stopped counting, a
statement that linked only `Frame` named no sense its body uses. Each body was
read and the active senses it reaches are now linked, following the
convention in docs/corpus-model.md ("Which senses a statement links"):
- ordinary role on `eaee221f` (ordinary-role definition), `b5f35b0d`
  (preference-independent definition, whose body adds force but does not use
  `IndependentInstance`), `da3a45ec` (named coverage), `3ba47476` (bundle
  inconsistency) and `8c6a14f8` (no preference-independent reason, which, like
  the target, unfolds to the ordinary role);
- thin F6 on the credentialing bundle `2d39f0cf` and its controls `8f394797`.

None of these links creates an unbridged mixing. `f56b2ee7` stays unlinked
(below).

**Still open.** The target remains underdetermined: answerability (or the
restricted transfer) and universal aim satisfaction are open inputs, and the
constitutive route still gives no reason to an indifferent subject. The
registrations are conditional support options, not a discharge. The target
now records its connection plan to `STMT-GOD-EXISTS` through the open #933
normative-convergence bridge; the three bridge statements carry the same plan.
The thin-sense link `DEF-EPISTEMIC-REASON-THIN-EXISTENCE` on
`STMT-THERE-ARE-EPISTEMIC-REASONS` (#1114) is still blocked, but now by real
passages between the thin and ordinary-role senses: `5ce876b8`,
`EP-ROLE-ORDINARY-FROM-THIN`, `EP-ROLE-NAMED-DEFINITION-ELIMINATION` and
`EP-ROLE-INDEPENDENT-FROM-THIN` would mix senses `_2` and `_4` without a premise
whose type relates them (consideration presentation and the ordinary
definition relate them only jointly). The same link would also mix senses `_4`
and `_5` of `PRO_TANTO_SUPPORT_THRESHOLD_FULL_BELIEF` (`a6f612f9`), which
registers `EpistemicRole` and `ThereAreEpistemicReasons` as two of its senses.
A further cheap test: `AuthorityRivalBundleInconsistent` should stay
inconsistent with `ActualForceTransfer` in place of answerability (a weaker
member). Next step: a checked thin-to-ordinary transfer
(`ConsiderationPresentation f → OrdinaryDefinition f → ∀ a p, f.Reason a p →
∃ r, OrdinaryInstance f a r (f.believe p)`) and decomposed registrations of
those routes, plus a review of whether that disambiguation's senses are
meanings of one term.

The review also corrected the constitutive-aim paraphrase and theorem comments:
the type requires universal aim satisfaction but does not encode why the aim
belongs to belief or whether it is a desire. The frozen theorem types and
proof bodies are unchanged.
