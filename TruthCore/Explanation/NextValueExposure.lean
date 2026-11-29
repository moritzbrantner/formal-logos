module

public import TruthCore.Explanation.AdjacentPairContainment
public import TruthCore.Results.Explanation.NoFoundationLawChaos.Adapters

/-! Populated one-step recombination and the #1808 stance discipline.

#2103 slice 1 (the owner's "metaphysical explosion" chain, #1867/#1874/#1927).
The Lean-only adapter `selector_internalDiscipline` reaches #1808's
`internalDiscipline` through `WholeSuffixRich` at every cutoff, which needs
#1874's infinite-prefix closure. This module states the weaker inputs that
suffice for the same stance conclusion: a populated selector with one-step
recombination at every observation cutoff. Only the two opposite *next*
values matter, because the stance's strict norm evaluates each method and
policy on the common observed record `on`.

Everything is relative to the existing Boolean traces, the selector
`Admitted` of #1874 and the #1808 stance. `allowed` is a supplied selector,
not metaphysical possibility; `entitled` is the stance's own attributed
entitlement predicate, not epistemic warrant (DISAMB-LAW-ACTUALITY-743,
DEF-SELF-APPLICATION-NORM). No inference from brute contingency or from the
absence of an ultimate explanation to recombination is stated here; that
bridge stays open (attempt 6d1c811e). -/

@[expose] public section

namespace TruthCore.Explanation.NextValueExposure

open TruthCore.Modern.Hume.Induction (Trace delayedFailure)
open TruthCore.Epistemology.UltimateExplanation (on)
open TruthCore.Epistemology.NoFoundationPractice
open TruthCore.Explanation.NoFoundationLawChaos
open TruthCore.Explanation.AdjacentPairContainment
open TruthCore.Results.Explanation.NoFoundationLawChaos.Adapters (selectorStance)

/-- At every observation cutoff `n` the selector admits at least one complete
history agreeing with the recorded all-true prefix through `n`. -/
def PopulatedAtEveryCutoff (allowed : Trace → Prop) : Prop :=
  ∀ n, ∃ f, Admitted allowed n f

/-- #1874's one-step recombination (`OneStepRich`) holds at every observation
cutoff for the same fixed selector. -/
def OneStepRichAtEveryCutoff (allowed : Trace → Prop) : Prop :=
  ∀ n, OneStepRich allowed n

/-- At every cutoff `n`, both Boolean values occur at the next coordinate
`n+1` among admitted histories (`BitRich` of #1927 at `k = n+1`). -/
def NextValueRich (allowed : Trace → Prop) : Prop :=
  ∀ n, BitRich allowed n (n+1)

/-- #1808's internal discipline for the selector's stance (it admits exactly
the selector-admitted histories at each cutoff; `entitled` is supplied):
endorsing its own strict guarantee norm excludes every strict entitlement,
and holding any strict entitlement violates that norm. This is a conditional
inconsistency of the stated stance, not a verdict on fallible warrant. -/
def SelectorStanceDiscipline (allowed : Trace → Prop)
    (entitled : Claim → Prop) : Prop :=
  ((strictNorm (selectorStance allowed entitled)).Holds
      (selectorStance allowed entitled).entitled →
    ∀ c, ¬ (selectorStance allowed entitled).entitled c) ∧
  ((∃ c, (selectorStance allowed entitled).entitled c) →
    ¬ (strictNorm (selectorStance allowed entitled)).Holds
      (selectorStance allowed entitled).entitled)

/-- Every complete history except uninterrupted truth `on`. -/
def notOnClass (f : Trace) : Prop := f ≠ on

/-- Uninterrupted truth or a single permanent failure at a positive time:
exactly #1808's two-successor population, read as one fixed selector. -/
def singleFailureClass (f : Trace) : Prop :=
  f = on ∨ ∃ k, f = delayedFailure (k+1)

/-- Exact scope of the composition and its controls.

1. (Step 1) Next-value richness alone gives the stance discipline, for
   every entitlement predicate.
2. (Step 2) Populated one-step recombination at every cutoff gives next-value richness
   (through #1874's finite richness and #1927's pair richness).
3. Prefix closure is idle: the selector excluding only `on` is populated and
   one-step rich at every cutoff, yet `on` is never admitted, so #1808's own
   `BothSuccessors` premise, whole-suffix richness and prefix closure all
   fail for it.
4. Re-presentation probe (#2190) for step 2: #1808's single-failure selector
   is next-value rich (and so satisfies the discipline for every entitlement
   predicate) while one-step recombination fails at every cutoff. So
   next-value richness does not give back the recombination premises.
5. Nonvacuity: the unrestricted selector satisfies both premises.
6. Step 1 is a characterization, not independent support: next-value
   richness holds exactly when the discipline holds for every entitlement
   predicate. For a single entitlement predicate the converse fails whenever
   the entitled set contains some claim, forecast or policy, that fails the
   strict standard on some admitted history (for example when nothing is
   entitled the discipline holds of every selector).
7. Next-value richness at every cutoff gives both values at every later
   coordinate after each cutoff (witnesses for k come from cutoff k-1 and are
   admitted at every earlier cutoff), but not arbitrary joint patterns: the
   single-failure selector is next-value rich, yet after cutoff 0 no admitted
   history has the pair false, true at times 1 and 2. -/
def Controls : Prop :=
  (∀ allowed, NextValueRich allowed →
    ∀ entitled, SelectorStanceDiscipline allowed entitled) ∧
  (∀ allowed, PopulatedAtEveryCutoff allowed →
    OneStepRichAtEveryCutoff allowed → NextValueRich allowed) ∧
  (PopulatedAtEveryCutoff notOnClass ∧ OneStepRichAtEveryCutoff notOnClass ∧
    (∀ entitled, ¬ BothSuccessors (selectorStance notOnClass entitled)) ∧
    (∀ n, ¬ WholeSuffixRich notOnClass n) ∧
    ∀ n, ¬ PrefixClosed notOnClass n) ∧
  (NextValueRich singleFailureClass ∧
    (∀ entitled, SelectorStanceDiscipline singleFailureClass entitled) ∧
    ∀ n, ¬ OneStepRich singleFailureClass n) ∧
  (PopulatedAtEveryCutoff allHistoryClass ∧
    OneStepRichAtEveryCutoff allHistoryClass) ∧
  (∀ allowed, NextValueRich allowed ↔
    ∀ entitled, SelectorStanceDiscipline allowed entitled) ∧
  (∀ allowed, NextValueRich allowed → ∀ n k, n+1 ≤ k → BitRich allowed n k) ∧
  ¬ AdjacentPairRich singleFailureClass 0

end TruthCore.Explanation.NextValueExposure
