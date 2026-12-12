# A reason to prefer a necessary foundation (#2315)

**Under a contrastive standard with comparable support, yes.** Both accounts
explain the detector. On one the initial bearer could have been absent, and
its presence remains unexplained. On the other there is no such contrast.
An investigator who takes removing that outstanding question to improve the
epistemic case, other things equal, has a pro tanto reason to prefer belief
in the second account. The same detector evidence supports the bearer's
presence on *both* accounts. It cannot do the additional work of justifying
equal support for their modal claims.

[Lean definitions](../../TruthCore/Logic/FoundationPreference.lean) ·
[Proofs](../../TruthCore/Results/Logic/FoundationPreference/Solution.lean) ·
[Attempt](../../corpus/attempts/78dd7c0f-f0a8-480c-b06c-17e1162331b9.json).
Analyst formulations. Attribution deferred.

## What the standard asks of an investigator

1. Fix the question, available accounts and meanings. Use the same rule
   for both. In the finite profile order, more warranted coverage is better,
   fewer unresolved questions and fewer unsupported posits are better.
   Compare sets by inclusion. Every admitted ranking must honor each
   elementary improvement. Orders can be partial.
2. Count the comparison against a rival as favoring belief in the proposal
   just when **no admitted ranking leaves the rival maximal in the pair**.
   At least one ranking is required. This is the disputed epistemic standard
   [Survey](../../corpus/definitions/6f51a154-a15e-44a1-88aa-ea19890fe219.json).
   Assessability and applicability are also required. A tie or incomparable
   pair in even one ranking blocks this type of comparative support.
3. Apply the ordinary role of epistemic favoring
   [eaee221f](../../corpus/statements/epistemic-reason-ordinary-role-definition.json)
   to the consideration *comparison against this rival*, directed at the
   belief attitude toward the proposed account. Use presentation
   [1b74e22c](../../corpus/statements/epistemic-reasons-have-consideration-presentation.json)
   for the same investigator and content. Distinct accounts have distinct
   content and comparison labels. Faithfulness of the labels to the accounts
   remains an interpretation obligation.

[The general result](../../corpus/results/cd3e56a1-9443-43c8-a528-e0d7969a9374.json)
derives `DominanceReasonBridge` for `ForBelief`. In a finite partial order,
Mathlib's `strictMono_iff_forall_covBy` makes the step condition equivalent
to strict monotonicity. By `rank_lt_of_dominates`, every admitted order
places a dominator strictly higher. This eliminates the rival from the
maximal choices in that pair while preserving the dominator. The ordinary
role premise gives an attributed consideration. `reasonAtBelief` gives
the thin reason at this content. The reverse comparison supplies no
consideration by this test. Reasons from other comparisons remain possible.
There is no inference from the mere existence of epistemic reasons (F6)
to any particular instance. In the other direction,
[the verdict](../../corpus/results/500c664b-11a9-45f0-875f-75ec770bcdd6.json)
and [the original comparison with its own open application](../../corpus/results/b3b0e56a-8e1b-4129-a55f-b69dc99ff473.json)
each supply an F6 witness. Both steps are transcriptions. They extract
the same investigator and one belief content already covered by the
respective conclusion. They supply no independent warrant for F6.

The rationale is that a proposed explanation should withstand the very
questions it prompts. Gaining an answer without losing coverage or adding
a burden is progress toward understanding. Requiring agreement across
admissible rankings prevents a trade between unrelated merits from being
settled by an arbitrary weighting. Neither principle names God or requires
that every question has an answer. Admitting the criteria as **grounds
for belief** adds a substantive commitment. In particular the elementary
improvement principle already gives strict value to eliminating one open
question. The order theorem supplies no additional warrant for that choice.

## Two comparisons

The [earlier example](epistemic-reasons-preconditions.md#foundations-compared-under-three-stopping-rules-2315-slice-2-2026-12-02)
has no bearers. `ranking` and `original` use `part1`, `part4` and `part5`
of the original Solution. Under the contingent-only rule the proposals
`np` and `ni` each get the consideration against `b`, and neither gets
it against the other. Judged by their own criteria `np` and `b` tie.
These are separate conditional uses of the standard. The labels do not
encode agency. Declining to explain in that example is a distinct option
from withholding belief about a specific bearer.

[The existence test](../../corpus/results/34ae8b91-abfa-40bd-8fe0-8ea097944e4e.json)
uses `bruteBearerControl` and `primitiveArena`. The two options compare
interpretations. In each, the same bearer (false) explains the detector
(true) at a. The detector occurs only at a. The bearer persists at b without
the detector, so neither explanation is a modal copy of its target. At c
the bearer is absent on the brute account and present on the other. Both
accounts preserve the evidence from the detector for the bearer. Neither
supplies a reason why the bearer itself exists. Each bearer is indispensable
to the detector in its own interpretation in the `Foundation` sense.

| Test with the same detector | Necessary account | Brute contingent account |
| --- | --- | --- |
| Warranted coverage | Detector | Detector |
| Unresolved under contingent-only | None | Initial bearer |
| Unresolved under own criterion | None by necessity | None by terminal status |
| Unresolved if every unexplained posit is questioned | Initial bearer | Initial bearer |
| Local token coverage for contingent beings | Holds | Fails at initial bearer |

The third stopping comparison follows from the absence of an explanation
for the initial bearer on either side. Neither account gives the initial bearer a token. The token for the detector is the
same in both. The projection preserves contingency and transfers explained
existence facts to tokens. `localExistenceOfContingentFacts` gives the
positive case of [608a262d](../../corpus/statements/608a262d-08fe-4dfd-9413-67e2ecf35b84.json).
The absence at c exposes a new contingent bearer without a token in the
other case. The token rule is tested here, never a premise in selecting
the winner. The model stipulates presence, explanation and warrant. It
offers no evidence that these worlds are genuine metaphysical alternatives.

[The verdict](../../corpus/statements/39a625e4-7838-485f-880d-1d7b4e93443f.json)
takes the licensed bridge, the [profile gain](../../corpus/statements/2710ab4c-43a4-42f9-899a-70c58ab06932.json)
and the [open application](../../corpus/statements/73d186cb-cd35-429b-bef0-d837fbd96fa3.json).
[The sensitivity test](../../corpus/results/8fca5db0-1a48-432b-9762-2a60022c5c0f.json)
checks an investigator's explicit attribution table against two orders,
one taking independent support first and another taking resolution first.
Each retains the entire profile for ties. Both back the necessary account
when support is matched. Withhold support for persistence alone and the
orders divide. Accepting just the first then permits a comparative
consideration in the other direction, with a different stipulated
attribution table. The construction allows either account to be correct.

## Provisional judgment

The [case for asking the contrastive question](epistemic-reasons-preconditions.md#warrant-for-the-contingent-only-stopping-rule-2315-2026-12-05)
is stronger than the case for treating its removal as evidence. The
brute account can explain and sustain inquiry about the detector. Its price
is an unexplained difference in the initial bearer's presence. On the
necessary account the price is independent warrant for ruling out the very
absence at issue. A claim of persistence can remove a question without
improving the evidence. The detector cannot distinguish the two accounts
because its only occurrence is shared, and at the world that separates them
it is absent on both. This is a reason to withhold an overall preference on
this evidence. It leaves the conditional preference and the direct case
for primitive commitments intact.

Reassess with an independent restriction or witness concerning absence at c
for this very bearer, or a warranted explanation of its presence. Test
whether such a reason changes coverage, the support assignment, or the
warrant for the stopping rule. Keep the same burden for the two modal
claims. No result supplies categorical assent, personal agency or the
truth of the local existence premise.
