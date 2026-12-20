# Pilot of the draft method on crux 1: explanation or brute fact

Draft, 2026-12-13. A trial of [the draft method](../method.md) on existing evidence. No new Lean. Nothing here is a registered result or changes a computed status. Analyst formulations; attribution deferred.

## Question and answers

Does every contingent existence fact have an explanation, or can some be brute?

| Answer | Content |
| --- | --- |
| A1 | Every contingent truth has an explanation that necessitates it. |
| A2 | Every contingent existence fact has an explanation (universal ancestry, `a96fb7a4`). Nothing is claimed for other contingent truths, and explanations need not necessitate. |
| A3 | Some contingent existence fact has no explanation, under a stated rule for which facts are exempt. |
| A4a | Explanations are demanded in ordinary cases and some case is exempted with no rule. |
| A4b | No explanation is ever demanded; explanations are accepted where found. |

Coverage is not shown in Lean. A1 was narrowed to the necessitating form and A4 split in two during the pilot, because the checks gave different results for the parts.

**Assumed for the pilot, not yet accepted under the method:** some truth is contingent.

## Check results

| Check | A1 | A2 | A3 | A4a | A4b |
| --- | --- | --- | --- | --- | --- |
| 1 Contradiction | **fail** | pass | pass | pass | pass |
| 2 Self-refutation | pass | pass | pass | pass | pass |
| 3 Self-undermining | pass | pass | **untested** | **untested** | **untested** |
| 4 Arbitrary exception | pass | pass | depends on the rule | **fail** | pass |
| 5 Explains less | n/a | open | open | n/a | open |
| 6 Costs more | n/a | open | open | n/a | open |

Evidence for each cell:

- **1, A1 fails.** `collapseCore` (`0f3d25c7`) and `core_necessitating`: coverage of contingent truths by factive necessitating reasons, with an aggregate fact or with well-founded explanation, leaves no contingent truth. This is a derivation. It contradicts the pilot assumption. The collapse does not transfer to A2 (`strengthMap`).
- **2, all pass.** Tried: `stanceMap` (`PSR-SELF-APPLICATION-STANCE-MAP`). It binds only a stance whose stated rule is "nothing needs a reason", which none of the five is. [Stopping points](stopping-points-746.md) records no internal inconsistency of a rival.
- **3, untested for A3, A4a, A4b.** The repository tested one form only: with every future admitted, no forecast is right in every admitted future (`NoFoundationLawChaos`, `internalDiscipline`). That binds a zero-error norm, which a fallibilist does not hold, and the step from "no ultimate ground" to "every future admitted" is recorded as open. The probabilistic form is not in the repository: if an unexplained coming-to-be has no assignable chance, can observed regularity raise the probability of anything?
- **4, A4a fails.** `parity` (`6e7f5afd`): a stance whose demand is uniform in a feature, and which demands a reason for one fact, cannot accept as brute another fact sharing that feature. A4a has no rule, so it names no feature that separates the exempt case.
- **4, A3 by rule.** From the exemption table in [PSR self-application](psr-self-application-756.md):
  - "It is the foundation" or "it has no reason": **fail**. The table's words: this "merely relabels the exception".
  - "It is the first state in time": passes only for explanation by earlier events. It is silent on a simultaneous source.
  - "Dependence, not contingency, triggers the demand": **pass**. It names a difference and gives a positive reason for it (receiving from a supplier). It leaves open why the foundation exists when it could have been absent; that is check 5.
- **4, A2 passes.** A2 exempts necessary facts. The named difference: a fact that could not have been absent offers no contrast to explain.
- **5 and 6, open.** The profile in `ParetoDominance.lean` was only ever applied to two foundations, never to A2 against A3. Where a necessary foundation dominates a brute one, the notes and reviews say it does so by construction of the stopping rule, or only when its necessity has matched independent support ([foundation preference](foundation-preference.md), `docs/reviews/pr-2331.md`, `pr-2453.md`).

## Verdict

| Answer | Verdict | Decided at | Label |
| --- | --- | --- | --- |
| A1 | Rejected, given that some truth is contingent | check 1 | order-dependent: nothing later favours it, but the assumption is not yet accepted |
| A4a | Rejected | check 4 | robust against A2 and A3 on checks 1–4 |
| A2, A3 (dependence rule), A4b | **Blocked** | check 3 | — |

What would unblock it, in order:

1. **Check 3.** Run the probabilistic undermining argument against A3 and A4b. A fail for both decides for A2 at check 3. A fail for A4b only removes A4b.
2. **Check 5.** If A3 passes check 3, A2 explains more than A3 only if the explainer A2 requires has support independent of A2. Otherwise "A2 explains more" restates A2. That support is crux 2.

## What changed

- Two of five answers are rejected on derivations already in the repository.
- The surviving form of the brute-fact answer is fixed: the dependence rule. The other exemption rules fail check 4.
- The remaining disagreement is two named tests. The first has never been run here.

## What the pilot showed about the method

1. **Nothing is accepted yet, so check 1 has nothing to contradict.** The pilot had to assume contingency. The queue must start with the questions decided by checks 2 and 3 alone.
2. **"Untested" needs a definition.** Proposed: a check is tested when the strongest recorded argument for failure has been evaluated. A named argument not yet evaluated means untested.
3. **An untested check should block only when its result could reverse the comparison.** A4a is untested at check 3 and rejected at check 4; a fail at 3 would not help it.
4. **Check 5 can be gamed.** Any posit that "explains" something wins at 5 and pays only at 6, which then never decides. An explainer must count toward check 5 only if it has support independent of the answer under test.
5. **The robust label is nearly empty with check 6 in the list,** because the rejecting answer usually costs less. A more useful label says whether the verdict was decided by checks 1–4 (failures of the answer itself) or by checks 5–6 (comparison).
6. **Answers split during checking.** The method should say that a split is recorded as new answers and coverage is rechecked.

## Rerun with the fixes

Second pass, same day, under the amended [method](../method.md) and the [pilot floor](pilot-floor.md).

### Check 3, evaluated

The argument for failure, as an analyst reconstruction (the family is associated with Pruss and Koons; attribution deferred):

1. If a contingent thing can exist with no explanation, no chance attaches to its doing so.
2. Then the hypothesis "my present evidence arose with no explanation" cannot be called improbable.
3. So the answer that permits brute facts cannot trust the evidence it relies on.

Evaluation against the brute-foundation answer (A3, dependence rule):

- **Step 1 is true of objective chance and not of credence.** The fallibilist reply is that a low credence in such hypotheses needs no chance behind it. The argument needs the further premise that an unexplained fact admits no reasonable credence at all. No independent reason for that premise is recorded.
- **The same difficulty faces A2.** A2's explanations do not necessitate, so an explained outcome has no fixed chance either unless the explanation supplies one. A2 also has to dismiss explained sceptical hypotheses (a deceiving source) by a low credence.
- **Scope.** A3 with the dependence rule alone does not say when or how many underived things exist. Adding "whatever begins to exist depends on something" confines the brute fact to the foundation. That clause is a further commitment and counts at check 6.

Result: **pass for A3 and A4b**, revisable. The argument fails an answer only with a premise that itself lacks independent support, and its difficulty is shared by A2. This evaluation is the analyst's own reading. It has had no independent challenge and is not backed by a Lean result.

### Checks 5 and 6

- **Check 5.** Under the amended rule, A2 explains more than A3 only if the necessary explainer has support independent of A2. That is crux 2. The existing judgment there is parity ([foundational absence](foundational-absence-warrant.md): each side asserts a modal status for an underived thing that the evidence does not separate). On that judgment check 5 does not separate A2 from A3.
- **Check 6.** A2 commits to a universal principle and, with the other premises, to a necessary existent. A3 commits to an unexplained contingent foundation, the exemption rule, and the clause that confines bruteness to the foundation. Neither set of commitments contains the other, and neither has support the other lacks. No separation.

### Verdict after the rerun

| Answer | Verdict | Decided at | Price |
| --- | --- | --- | --- |
| A1 | Rejected **if** some truth is contingent; contingency is not floor | check 1, by failure | none recorded |
| A4a | Rejected | check 4, by failure | check 6 favours it over A2 |
| A2 against A3 (dependence rule, bruteness confined to the foundation) | **Tied** | all six checks exhausted | — |
| A4b | Tied with A3; not separately evaluated at 5 and 6 | — | — |

The tie is specific. The two answers differ only in the modal status of one underived thing, and no check reaches it. Under the queue rule the question re-enters only with new evidence for check 5 or a new check.

Candidates, none evaluated:

- **Evidence for check 5 from another argument family.** Support for a necessary existent that does not pass through an explanation principle, for instance from what necessary truths require. This is the horizontal move.
- **A seventh check.** None is proposed here. A check invented to break this tie would have to be one that is applied to every other question as well.

## Independent challenge of the check-3 evaluation

Same day. A fresh reviewer was asked to break the evaluation above. It read Koons and Pruss, "Skepticism and the principle of sufficient reason" (2021), sections 1 to 10, and the repository notes it cites; Pruss 2006 and 2017 were recalled, not read.

**Outcome: the pass is withdrawn. Check 3 is untested for A3 and A4b, and the verdict is Blocked, not Tied.** No fail is established either.

What the evaluation got wrong:

1. **It answered a weaker argument.** The published argument is mainly about knowledge and only partly about credence. Three parts were never evaluated:
   - *Applicability.* A restricted principle helps only if I can know, without relying on the evidence in question, that my present evidence falls under it. "Not a first event" is rejected on that ground. The repository already records this test and leaves it open ([contractive borrowed power](contractive-borrowed-power-1378.md), lines 606 to 619).
   - *Likelihood.* A low prior for "this arose unexplained" bounds its posterior only as far as the evidence is probable under "explained": the posterior is at most δ/(δ+(1−δ)ε), and the likelihood of the evidence given "unexplained" has no determinate value (`TruthCore.Explanation.BruteFoundationTests.posterior_le_top`, `low_prior_gives_no_bound`).
   - *Brute totality.* If the foundation's existence and whole character are unexplained, a foundation that is orderly only so far is not excluded, so beliefs about the future are not safe.
2. **"No independent reason is recorded" was true of the repository only.** The authors give three reasons for the step from no chance to no reasonable credence. None was evaluated.
3. **The confining clause was never put through check 4.** "Whatever begins to exist depends on something" needs a stated reason why beginning is relevant to dependence. If "begins" covers a first state, the clause forces the foundation to be beginningless.
4. **A4b was lumped with A3.** It has no restricting clause, so the applicability argument reaches it in full.

What survives:

- **Parity holds only in part.** Deceiver hypotheses face every answer. But there is a named difference: something that explains can carry a propensity and so fix a likelihood; an unexplained event has nothing prior for a probability to be relative to. A2 can add "the explainer fixes likelihoods". A3 cannot add it at the foundation.
- **No fail is established.** The argument needs norms of knowledge (safety, objective chance) that a fallibilist may decline. Three repository notes agree that this is open ([PSR self-application](psr-self-application-756.md) lines 54 and 92 to 99, [ultimate explanation and knowledge](ultimate-explanation-and-knowledge-737.md) lines 403 to 424, [PSR strength](psr-strength-755.md) line 199).

### Corrected cells and verdict

| | A2 | A3 (confined) | A4b |
| --- | --- | --- | --- |
| Check 3 | pass against the unexplained-evidence argument; the brute-totality argument needs the added premise that the explainer constrains outcomes | **untested** | **untested**, more exposed than A3 |

A2 against A3: **Blocked at check 3.** The result could reverse the comparison.

### What would test it

Small enough to state exactly; the first three and the fifth are short Lean propositions.

1. **Posterior bound.** With prior δ for "unexplained", likelihood ε under "explained" and no constraint on the likelihood under "unexplained", the posterior of "unexplained" ranges up to δ/(δ+ε(1−δ)). A low prior alone gives no bound.
2. **Parity lemma.** The same range holds for an explained hypothesis whose likelihood is unspecified. The whole asymmetry is then one explicit premise: the explainer fixes a likelihood.
3. **Clause consistency.** "The foundation is underived", "whatever begins depends on something" and "a first state begins" contradict a temporally first foundation.
4. **Safety.** A brute foundation yields a nearby world that diverges in the future. So does a necessary source with non-necessitated output, unless a premise about nearness is added. Isolate that premise.
5. **Defeat from symmetry.** From the existing `parity` plus "my evidence is not provably outside the exempt feature", derive that the evidence may be exempt. The dependence rule then blocks the sceptical argument only with an applicability premise.

An upstream question for the queue: **does knowing require safety or objective chance, or is a reasonable credence enough?** The check-3 result for A3 and A4b differs between the two.
