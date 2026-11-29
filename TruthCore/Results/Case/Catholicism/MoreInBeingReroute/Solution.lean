module

public import TruthCore.Case.Catholicism.PreexistenceWithoutTransfer
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3QuartaViaMaximumSchema
public import TruthCore.Results.Aquinas.SummaTheologiae.AtMostOneMaximeEns.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGod.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.QuartaViaDegreeFork.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.QuartaViaForkElimination.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge.Solution
public import TruthCore.Results.Case.Catholicism.AttributeHubConnections.Solution
public import TruthCore.Results.Case.Catholicism.AttributesFromEsse.Solution
public import TruthCore.Results.Case.Catholicism.FromEfficientRegressWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.FromEfficientRegressWithClassicalAttributesIdentity.Solution
public import TruthCore.Results.Case.Catholicism.FromPrimaViaViaFullDescription.Solution
public import TruthCore.Results.Case.Catholicism.FromPrimaViaViaMaximeEns.Solution
public import TruthCore.Results.Case.Catholicism.FromPrimaViaWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.FromPrimaViaWithClassicalAttributesIdentity.Solution
public import TruthCore.Results.Case.Catholicism.FromPrimaViaWithQ11Uniqueness.Solution
public import TruthCore.Results.Case.Catholicism.FromQuartaViaWithClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.FromQuartaViaWithoutTruthBridge.Solution
public import TruthCore.Results.Case.Catholicism.MaximalBeingCauseExclusion.Solution
public import TruthCore.Results.Case.Catholicism.QuartaViaClassicalWitness.FromMaximeEns
public import TruthCore.Results.Case.Catholicism.QuartaViaClassicalWitness.Solution
public import TruthCore.Results.Case.Catholicism.StageOneViaFullDescription.Solution
public import TruthCore.Results.Case.Catholicism.StageOneViaMaximeEns.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributes.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesAll.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesIdentity.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.GodHasIntellect.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.GodHasWill.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.GodIsInfinite.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.GodIsOne.Solution
public import TruthCore.Results.Case.Catholicism.StageTwo.GodIsSimple.Solution
public import TruthCore.Results.Case.Catholicism.StagesOneTwo.Solution
public import TruthCore.Results.Case.Catholicism.StagesOneTwoIdentity.Solution
public import TruthCore.Results.Case.Catholicism.StagesOneTwoQ11.Solution
public import TruthCore.Results.Case.Catholicism.StrengthConsumers.IdentityWitness.Solution
public import TruthCore.Results.Case.Catholicism.StrengthConsumers.Q11Witness.Solution
public import TruthCore.Results.Case.Catholicism.StrengthConsumers.RootFull.Solution
public import TruthCore.Results.Case.Catholicism.StrengthConsumers.RootIdentity.Solution
public import TruthCore.Results.Case.Catholicism.StrengthConsumers.RootQ11.Solution
public import TruthCore.Results.Case.Catholicism.StrengthConsumers.StageOneFull.Solution
public import TruthCore.Results.Causality.GradedSupportFoundation.Solution
public import TruthCore.Results.Causality.PriorityInBeing.Solution
public import TruthCore.Results.Causality.TermSenseForks4.Solution

/-! Siblings of the consumers of 'more such' (d5a94eb1) that use it only at esse,
with the instance at esse `CauseOfBeingIsMoreInBeing` (cffad050) in place of the
unrestricted premise. Each declaration copies its original proof; only the
hypothesis type, its applications (the respect argument esse is dropped) and
references to other re-routed declarations change. #1517/#1519.
Thirty-three of these declarations are registered results (specs/more-in-being-reroute.toml).
The others are kept as Lean helpers: their original arguments carry an allowlisted
sense mixing that a new argument may not inherit, or their conclusion is off the root
routes (docs/notes/strength-consumer-audit.md, re-route section). -/

@[expose] public section

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Latin.Aquinas.SummaTheologiae.HomogeneousScaleReading
open TruthCore.Logic.MaximumOrder
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Latin
open TruthCore.Latin.Aquinas
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Latin.Aquinas.SummaTheologiae.HomogeneousScaleReading
/-- Re-routed sibling (#1517): the hypothesis `hCause` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The source-shaped causal comparative becomes the schema's strict ascent
only after the homogeneous-scale representation is supplied. -/
theorem causesRaiseDegree {Being Respect : Type}
    [Preorder Being] {InAct : Being → Respect → Prop}
    {MoreIn : Respect → Being → Being → Prop}
    {CausesIn : Being → Being → Respect → Prop} {r : Respect}
    (h : HomogeneousScaleReading InAct MoreIn r)
    (hCause : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn r) :
    (perfectionOrderSystem CausesIn r).CausesRaiseDegree :=
  fun c x hne hc => (h.2 c x).mp (hCause c x hne hc)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Latin.Aquinas.SummaTheologiae.HomogeneousScaleReading

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (AtMostOneMaximeEns)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.AtMostOneMaximeEns
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: There is at most one maximum in being. From the *quarta via*'s genus principle
(what is maximally such in a genus causes all others of that genus), Aristotle's
*Metaphysics* II.1 (a cause of a quality in another is more such than it), and
excluded middle. If `m'` were other than `m`, then `m`, being maximal in being,
would cause the being of `m'` (genus principle at *esse*; `m'` has being); a cause
of another's being is more a being than it (*Metaphysics* II.1); but nothing is
more a being than `m'`, which is also maximal. So `m'` is not other than `m`, and
by excluded middle `m = m'`. No ordering property of `MoreIn` (antisymmetry,
totality) is used: the causal premises exclude a tie. -/
theorem atMostOneMaximeEns {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    AtMostOneMaximeEns InAct MoreIn esse := by
  intro m m' hMax hMax'
  -- INF-AQUINAS-AT-MOST-ONE-MAXIME-ENS: m' is not other than m
  have hNotOther : ¬ m' ≠ m := by
    intro hNe
    have hCauses : CausesIn m m' esse := hGenus esse m hMax m' hNe hMax'.1
    have hMore : MoreIn esse m m' := hCauseMore m m' (fun h => hNe h.symm) hCauses
    exact hMax'.2 m hMore
  -- excluded middle on m = m'
  cases hEM (m = m') with
  | inl hSame => exact hSame
  | inr hOther => exact absurd (fun h => hOther h.symm) hNotOther
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.CausalPerfectionTransfer
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic.StrengthComparison
open TruthCore.Greek.Aristotle.Metaphysics
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: A separate full-description application. The genus premise at esse
establishes universal causal scope before naming m; uniqueness reuses the
existing theorem. No witness is created and no God-to-maximum converse inferred. -/
theorem naming {Being Respect : Type}
    (InAct : Being → Respect → Prop) (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    MaximeEnsIsGod InAct MoreIn esse God := by
  have hUnique := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns.atMostOneMaximeEns
    InAct MoreIn CausesIn esse hGenus hCauseMore hEM
  have hReduced := reducedDescription InAct MoreIn CausesIn esse ComponentOf PriorSimply
    God hBeing hTransfer hNoComponent hFirstBeing hFull
  intro m hMax
  exact hReduced m hMax (hGenus esse m hMax) (fun m' hm' => hUnique m' m hm' hMax)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.CausalPerfectionTransfer

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (FirstUnmovedMoverIsFirstBeing IsFirstUnmovedMover
  MaximeEnsIsGod SimplyPriorIsCauseOfBeing)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The first-being bridge of #166, derived through the *quarta via*. Something
`m` is maximal in being (`quartaVia`). Nothing other than `m` is simply prior to
it: what is simply prior to `m` causes its being (open premise
`SimplyPriorIsCauseOfBeing`), a cause of another's being is more a being than it
(*Metaphysics* II.1), and nothing is more in being than `m`. Every first mover
moved by none is `m` (`firstMoverIsMaximeEns`), so it is the first being. -/
theorem firstMoverIsFirstBeing {Being : Type} {Respect : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (PriorSimply : Being → Being → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect) (God : Being → Prop)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hInAct : MovesOnlyAsInActReading MovesIn InAct)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hGod : MaximeEnsIsGod InAct MoreIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hPriorCause : SimplyPriorIsCauseOfBeing PriorSimply CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    FirstUnmovedMoverIsFirstBeing MovedIn MovesIn PriorSimply := by
  -- INF-AQUINAS-ST-I-Q2-A3-QUARTA-VIA (result AQUINAS-ST-I-Q2-A3-QUARTA-VIA)
  obtain ⟨m, hMax, _⟩ := QuartaVia.quartaVia InAct MoreIn CausesIn bonum verum nobile
    esse hGrades hApproach hTrue hGenus
  -- INF-AQUINAS-FIRST-MOVER-IS-FIRST-BEING: whatever else is simply prior to m
  -- causes its being, so it is more in being than m, which nothing is
  have hFirst : IsFirstBeing PriorSimply m := by
    intro y hPrior
    cases hEM (y = m) with
    | inl hSame => exact hSame
    | inr hOther =>
      exact absurd (hCauseMore y m hOther (hPriorCause y m hPrior)) (hMax.2 y)
  -- INF-AQUINAS-FIRST-MOVER-IS-MAXIME-ENS (result AQUINAS-ST-I-Q2-A3-FIRST-MOVER-IS-MAXIME-ENS)
  have hIdent := FirstMoverIsMaximeEns.firstMoverIsMaximeEns MovedIn MovesIn InAct
    MoreIn CausesIn esse God hGenus hInAct hBeing hGod hApplied hEM
  -- every first mover moved by none is m, hence the first being
  intro f hF
  rw [hIdent f hF m hMax]
  exact hFirst
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGod
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (AtMostOneMaximeEns MaximeEnsIsGod GodNamesTheUniqueMaximeEns)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGod
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Whatever is maximal in being is God. Let `m` be maximal in being. By the genus
principle at *esse*, `m` causes the being of every other being. By the uniqueness
result (`AQUINAS-ST-I-Q2-A3-AT-MOST-ONE-MAXIME-ENS`), every being maximal in being
is `m`. So `m` is the only being that is above all and the principle of all, and
by the open premise `GodNamesTheUniqueMaximeEns` (the reduced nominal
description suffices; supported by q.13 a.8 ad 2 and *et hoc dicimus Deum*), `m`
is God. -/
theorem maximeEnsIsGod {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God) :
    MaximeEnsIsGod InAct MoreIn esse God := by
  intro m hMax
  -- INF-AQUINAS-AT-MOST-ONE-MAXIME-ENS (result AQUINAS-ST-I-Q2-A3-AT-MOST-ONE-MAXIME-ENS)
  have hUnique : AtMostOneMaximeEns InAct MoreIn esse :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns.atMostOneMaximeEns InAct MoreIn CausesIn esse hGenus hCauseMore hEM
  -- INF-AQUINAS-MAXIME-ENS-IS-GOD: m causes the being of all others and is the only maximum
  have hCauses : CausesAllInGenus InAct CausesIn esse m := hGenus esse m hMax
  have hOnly : ∀ m', IsMaximumIn InAct MoreIn esse m' → m' = m :=
    fun m' hMax' => hUnique m' m hMax' hMax
  exact hName m hMax hCauses hOnly
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGod

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (MaximumInBeingIsFirstBeing MaximeEnsIsGod AtMostOneMaximeEns GodNamesTheFullyDescribedPrinciple
  CauseOfBeingCausesEveryPerfection CausesEveryPerfectionOfOthers RemoteFromAll)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Version (a) of the discharge (owner decision on #143, 2026-10-24): the
unique maximum in being meets the fuller nominal definition, so it is God. Let
`m` be maximal in being. By the genus principle at *esse* it causes the being of
every other being; by the uniqueness result it is the only maximum. It causes
every perfection of every other being: whatever another being is in act in, that
being has being (q.4 a.1 ad 3), so `m` causes its being and, by the open bridge
`CauseOfBeingCausesEveryPerfection`, that perfection. And it is part of nothing:
it is the first being (open bridge `MaximumInBeingIsFirstBeing`), and no
component is the first being (q.3 a.8). So the fuller description applies. -/
theorem maximeEnsIsGodViaFullDescription {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    MaximeEnsIsGod InAct MoreIn esse God := by
  intro m hMax
  -- INF-AQUINAS-FULL-DESCRIPTION-CAUSE-OF-BEING: the genus principle at esse
  have hCauses : CausesAllInGenus InAct CausesIn esse m := hGenus esse m hMax
  -- INF-AQUINAS-AT-MOST-ONE-MAXIME-ENS (result AQUINAS-ST-I-Q2-A3-AT-MOST-ONE-MAXIME-ENS)
  have hUnique : AtMostOneMaximeEns InAct MoreIn esse :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns.atMostOneMaximeEns InAct MoreIn CausesIn esse hGenus hCauseMore hEM
  -- INF-AQUINAS-MAXIME-ENS-CAUSES-EVERY-PERFECTION
  have hEvery : CausesEveryPerfectionOfOthers InAct CausesIn m :=
    fun x r hOther hAct => hPerfections m x r (hCauses x hOther (hBeing x r hAct)) hAct
  -- INF-AQUINAS-MAXIME-ENS-REMOTE-FROM-ALL
  have hRemote : RemoteFromAll ComponentOf m :=
    fun x hComponent => hNoComponent m x hComponent (hFirstBeing m hMax)
  -- INF-AQUINAS-MAXIME-ENS-IS-GOD-VIA-FULL-DESCRIPTION
  exact hFull m hMax hCauses hEvery hRemote (fun m' hMax' => hUnique m' m hMax' hMax)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (MaximumInBeingIsFirstBeing MaximeEnsIsGod AtMostOneMaximeEns GodNamesTheFullyDescribedPrinciple
  CauseOfBeingCausesEveryPerfection CausesEveryPerfectionOfOthers RemoteFromAll)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Separate sufficient equality-decision interface. All nonlogical premises remain open.
No existence follows from naming or identifying supplied witnesses. No necessity,
minimality, strict-strength or philosophical-discharge claim. The historical
end, where present, retains the existing structural transcription. -/
theorem maximeEnsIsGodViaFullDescription {Being : Type} {Respect : Type}
    [DecidableEq Being]
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    MaximeEnsIsGod InAct MoreIn esse God := by
  intro m hMax
  -- INF-AQUINAS-FULL-DESCRIPTION-CAUSE-OF-BEING: the genus principle at esse
  have hCauses : CausesAllInGenus InAct CausesIn esse m := hGenus esse m hMax
  -- INF-AQUINAS-AT-MOST-ONE-MAXIME-ENS (result AQUINAS-ST-I-Q2-A3-AT-MOST-ONE-MAXIME-ENS)
  have hUnique : AtMostOneMaximeEns InAct MoreIn esse :=
    by
      intro a b ha hb
      by_cases hSame : a = b
      · exact hSame
      · exact (hb.2 a (hCauseMore a b hSame
          (hGenus esse a ha b (fun h => hSame h.symm) hb.1))).elim
  -- INF-AQUINAS-MAXIME-ENS-CAUSES-EVERY-PERFECTION
  have hEvery : CausesEveryPerfectionOfOthers InAct CausesIn m :=
    fun x r hOther hAct => hPerfections m x r (hCauses x hOther (hBeing x r hAct)) hAct
  -- INF-AQUINAS-MAXIME-ENS-REMOTE-FROM-ALL
  have hRemote : RemoteFromAll ComponentOf m :=
    fun x hComponent => hNoComponent m x hComponent (hFirstBeing m hMax)
  -- INF-AQUINAS-MAXIME-ENS-IS-GOD-VIA-FULL-DESCRIPTION
  exact hFull m hMax hCauses hEvery hRemote (fun m' hMax' => hUnique m' m hMax' hMax)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuartaViaDegreeFork
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.QuartaViaDegreeFork
/-- Re-routed sibling (#1517): the hypothesis `hCause` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: On the stipulated homogeneous scale, the existing grades premise supplies
population. Either a maximum is a unique strict top causing being in every
other being and receiving no distinct cause of being, or every being has a
strictly higher being. Excluded middle is explicit. The unrestricted causal
comparative is an open strengthening; no maximum existence or causal chain is
assumed or established unconditionally. -/
theorem coverage {Being Respect : Type} [Preorder Being]
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse bonum verum nobile : Respect)
    (hScale : HomogeneousScaleReading InAct MoreIn esse)
    (hGenus : MaximumInBeingCausesAllBeingsReading InAct MoreIn CausesIn esse)
    (hCause : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    QuartaViaDegreeFork InAct MoreIn CausesIn esse := by
  obtain ⟨a, _, _⟩ := hGrades.1
  refine ⟨⟨a, hScale.1 a⟩, ?_⟩
  rcases hEM (∃ m, IsMaximumIn InAct MoreIn esse m) with hMax | hNoMax
  · obtain ⟨m, hm⟩ := hMax
    have hAllCause : ∀ x, x ≠ m → CausesIn m x esse :=
      fun x hx => hGenus m hm x hx (hScale.1 x)
    have hStrict : ∀ x, x ≠ m → MoreIn esse m x :=
      fun x hx => hCause m x (fun heq => hx heq.symm) (hAllCause x hx)
    have hIncoming : ∀ c, c ≠ m → ¬ CausesIn c m esse :=
      (perfectionOrderSystem CausesIn esse).maximal_has_no_distinct_cause
        (TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Latin.Aquinas.SummaTheologiae.HomogeneousScaleReading.causesRaiseDegree hScale hCause) ((hScale.isMaximumIn_iff_isMax m).mp hm)
    have hUnique : ∀ n, IsMaximumIn InAct MoreIn esse n → n = m := by
      intro n hn
      rcases hEM (n = m) with hSame | hOther
      · exact hSame
      · exact (hn.2 m (hStrict n hOther)).elim
    exact Or.inl ⟨m, hm, hStrict, hAllCause, hIncoming, hUnique⟩
  · apply Or.inr
    intro x
    rcases hEM (∃ y, MoreIn esse y x) with hGreater | hNoGreater
    · exact hGreater
    · exact (hNoMax ⟨x, hScale.1 x, fun y hy => hNoGreater ⟨y, hy⟩⟩).elim
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuartaViaDegreeFork

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuartaViaForkElimination
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Models.QuartaViaDegreeFork
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.QuartaViaForkElimination
/-- Re-routed sibling (#1517): the hypothesis `hCause` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Under the fork's background on the stipulated homogeneous scale, adding the
grades-to-maximum principle selects the strict causal top: `coverage` gives the
fork and `incompatible` excludes its unbounded horn. No premise is established,
and being, truth and God are not identified. -/
theorem strictTop {Being Respect : Type} [Preorder Being]
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse bonum verum nobile : Respect)
    (hScale : HomogeneousScaleReading InAct MoreIn esse)
    (hGenus : MaximumInBeingCausesAllBeingsReading InAct MoreIn CausesIn esse)
    (hCause : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    QuartaViaStrictCausalTop InAct MoreIn CausesIn esse := by
  rcases (TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuartaViaDegreeFork.coverage InAct MoreIn CausesIn esse bonum verum nobile
    hScale hGenus hCause hGrades hEM).2 with hTop | hUnbounded
  · exact hTop
  · exact (QuartaViaUnboundedCore.incompatible InAct MoreIn esse bonum verum nobile
      hApproach hGrades hUnbounded).elim
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuartaViaForkElimination

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (AtMostOneFirstUnmovedMover NaturalDirectionReducedToIntelligentImmobileDirector
  DirectingIsMoving GodNamesTheUniqueMaximeEns MaximeEnsGovernsNature)
open TruthCore.Results
open TruthCore.Results.Aquinas
open TruthCore.Results.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The *quinta via* converges on the *quarta via*. One intelligent first mover
moved by none governs nature (`AQUINAS-ST-I-Q2-A3-QUINTA-VIA-ONE-GOVERNOR`).
Something is maximal in being (`AQUINAS-ST-I-Q2-A3-QUARTA-VIA`), and every first
mover moved by none is that maximum (`AQUINAS-ST-I-Q2-A3-FIRST-MOVER-IS-MAXIME-ENS`,
with `AQUINAS-ST-I-Q2-A3-MAXIME-ENS-IS-GOD`). So the governor of nature is the
maximal being. A composition of verified results. -/
theorem governorIsMaximeEns {Being : Type} {Respect : Type} {End : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (NaturalBody HasCognition Intelligent God : Being → Prop)
    (RegularlyAttains Best ByChance TendsTo : Being → End → Prop)
    (Directs : Being → Being → End → Prop)
    (hLack : NaturalBodiesLackCognitionReading NaturalBody HasCognition)
    (hObs : NaturalBodiesActRegularlyForTheBestReading NaturalBody RegularlyAttains Best)
    (hNotChance : RegularityIsNotByChanceReading RegularlyAttains ByChance)
    (hDich : RegularBestByChanceOrByIntentionReading RegularlyAttains Best ByChance TendsTo)
    (hArrow : NonCognitiveTendingNeedsKnowingDirectorReading HasCognition Intelligent
      TendsTo Directs)
    (hReduce : NaturalDirectionReducedToIntelligentImmobileDirector MovedIn NaturalBody
      HasCognition Intelligent Directs)
    (hMoving : DirectingIsMoving MovesIn Directs)
    (hOne : AtMostOneFirstUnmovedMover MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hInAct : MovesOnlyAsInActReading MovesIn InAct)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God) :
    MaximeEnsGovernsNature InAct MoreIn esse NaturalBody Intelligent Directs := by
  -- AQUINAS-ST-I-Q2-A3-QUINTA-VIA-ONE-GOVERNOR
  obtain ⟨d, hFirst, hIntelligent, hGoverns⟩ :=
    QuintaViaOneGovernor.oneGovernor MovedIn MovesIn NaturalBody HasCognition Intelligent
      RegularlyAttains Best ByChance TendsTo Directs hLack hObs hNotChance hDich hArrow
      hReduce hMoving hOne
  -- AQUINAS-ST-I-Q2-A3-QUARTA-VIA
  obtain ⟨m, hMax, _⟩ := QuartaVia.quartaVia InAct MoreIn CausesIn bonum verum nobile esse
    hGrades hApproach hTrue hGenus
  -- AQUINAS-ST-I-Q2-A3-MAXIME-ENS-IS-GOD and -FIRST-MOVER-IS-MAXIME-ENS
  have hGod := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGod.maximeEnsIsGod InAct MoreIn CausesIn esse God hGenus hCauseMore
    hEM hName
  have hSame : d = m :=
    FirstMoverIsMaximeEns.firstMoverIsMaximeEns MovedIn MovesIn InAct MoreIn CausesIn esse God
      hGenus hInAct hBeing hGod hApplied hEM d hFirst m hMax
  -- INF-QUINTA-VIA-GOVERNOR-IS-MAXIME-ENS
  exact ⟨m, hMax, hSame ▸ hIntelligent, hSame ▸ hGoverns⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.QuintaViaGovernorIsMaximeEns

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodIsSimple
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem godIsSimple {Being : Type} {Respect : Type}
    (IsGod Composite : Being → Prop) (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse) :
    GodIsSimple IsGod Composite := by
  -- INF-STAGE2-GOD-IS-SIMPLE: a composite has a uniting cause of its being (q.3 a.7),
  -- which would be more a being than it (Metaphysics II.1); but God is maximal in being
  intro g hg hComposite
  obtain ⟨c, hOther, hCauses⟩ := hUniting g hComposite
  exact (hMaximal g hg).2 c (hCauseMore c g hOther hCauses)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodHasIntellect
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem godHasIntellect {Being : Type} {Respect : Type} {Principle : Type}
    (IsGod Composite ComposedOfMatterAndForm HasIntellect : Being → Prop)
    (ComponentOf PriorSimply : Being → Being → Prop)
    (essenceOf esseOf : Being → Principle)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf) :
    GodHasIntellect IsGod HasIntellect := by
  -- CATHOLICISM-STAGE2-GOD-IS-SIMPLE (imported)
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple IsGod
    Composite InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore
  -- INF-STAGE2-GOD-IS-IMMATERIAL: not a matter-form composite (simple, q.3 a.7) and a
  -- component of nothing (first being, q.3 a.8)
  -- INF-STAGE2-GOD-HAS-INTELLECT: the immaterial is intellectual (q.14 a.1)
  intro g hg
  exact hImmaterial g (fun hMatter => hSimple g hg ((hKinds g).1 hMatter))
    (fun y hComponent => hNoComponent g y hComponent (hFirstBeing g (hMaximal g hg)))
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodHasWill
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem godHasWill {Being : Type} {Respect : Type} {Principle : Type}
    (IsGod Composite ComposedOfMatterAndForm HasIntellect HasWill : Being → Prop)
    (ComponentOf PriorSimply : Being → Being → Prop)
    (essenceOf esseOf : Being → Principle)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasWill IsGod HasWill := by
  -- CATHOLICISM-STAGE2-GOD-HAS-INTELLECT (imported)
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    IsGod Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial
  -- INF-STAGE2-GOD-HAS-WILL: will follows intellect (q.19 a.1)
  exact fun g hg => hWillFollows g (hIntellect g hg)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodIsInfinite
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem godIsInfinite {Being : Type} {Respect : Type} {Principle : Type}
    (IsGod Composite ComposedOfMatterAndForm Infinite : Being → Prop)
    (essenceOf esseOf : Being → Principle)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite) :
    GodIsInfinite IsGod Infinite := by
  -- CATHOLICISM-STAGE2-GOD-IS-SIMPLE (imported)
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple IsGod
    Composite InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore
  -- INF-STAGE2-GOD-IS-HIS-OWN-ESSE: an esse other than the essence would be a composition
  intro g hg
  have hOwnEsse : esseOf g = essenceOf g := by
    cases hEM (esseOf g = essenceOf g) with
    | inl h => exact h
    | inr hOther => exact absurd ((hKinds g).2 hOther) (hSimple g hg)
  -- INF-STAGE2-GOD-IS-INFINITE (q.7 a.1: subsistent being is infinite)
  exact hInfinity g hOwnEsse
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.GodIsOne
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: God is one (ST I q.11; *Dei Filius* ch. 1, *unum*). Whatever is God is maximal in
being, and there is at most one maximum in being
(`AQUINAS-ST-I-Q2-A3-AT-MOST-ONE-MAXIME-ENS`). -/
theorem godIsOne {Being : Type} {Respect : Type}
    (IsGod : Being → Prop) (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hMaximal : GodIsMaximalInBeing IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    GodIsOne IsGod := by
  -- INF-STAGE2-AT-MOST-ONE-MAXIMUM (result AQUINAS-ST-I-Q2-A3-AT-MOST-ONE-MAXIME-ENS)
  have hUnique : AtMostOneMaximeEns InAct MoreIn esse :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.AtMostOneMaximeEns.atMostOneMaximeEns InAct MoreIn CausesIn esse hGenus hCauseMore hEM
  -- INF-STAGE2-GOD-IS-ONE
  intro g hg g' hg'
  exact hUnique g' g (hMaximal g' hg') (hMaximal g hg)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesAll
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesAll
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Conditional assembly at one being. The nine derived predicates imply the
primitive field only under the explicit open sufficiency premise; the
God-to-maximality naming converse is retained. This universal conditional
supplies no existence witness. -/
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  have hOne := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne.godIsOne σ.IsGod InAct MoreIn
    CausesIn esse hMaximal hGenus hCauseMore hEM
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple σ.IsGod
    Composite InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore
  have hPerfect := TruthCore.Results.Case.Catholicism.StageTwo.GodIsPerfect.godIsPerfect σ.IsGod
    InAct MoreIn CausesIn esse hMaximal hGenus hBeing hPreexist hEM
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    σ.IsGod InAct GoodIn MoreIn CausesIn esse hMaximal hGenus hBeing hGoodness hPerfections
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    σ.IsGod InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal σ.IsGod
    Eternal InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth hEternity
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite
    σ.IsGod Composite ComposedOfMatterAndForm Infinite essenceOf esseOf InAct MoreIn CausesIn esse
    hMaximal hUniting hCauseMore hKinds hEM hInfinity
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    σ.IsGod Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill σ.IsGod Composite
    ComposedOfMatterAndForm HasIntellect HasWill ComponentOf PriorSimply essenceOf esseOf InAct MoreIn
    CausesIn esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing hImmaterial
    hWillFollows
  -- INF-STAGE2-CLASSICAL-ATTRIBUTES-ALL
  intro g hg
  exact classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill hSuffice g
    ⟨hSimple g hg, hPerfect g hg, hGood g hg, hOne g hg, hInfinite g hg,
      hImmutable g hg, hEternal g hg, hIntellect g hg, hWill g hg⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesAll

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-STAGE2-CLASSICAL-ATTRIBUTES-ALL`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem godHasClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill):
    GodHasClassicalAttributes σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesAll.godHasClassicalAttributes
    σ (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct GoodIn MoreIn
    CausesIn esse ComponentOf PriorSimply Composite
    ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hSuffice hMaximal hGenus
    hCauseMore hEM hUniting hBeing hPreexist
    hGoodness hPerfections hFirstBeing hPrior (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1)
    hKinds hInfinity hEternity hNoComponent hImmaterial
    hWillFollows
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.ClassicalAttributesAll

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwo
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StagesOneTwo
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Connect the existing First/Fourth Way and full-description naming results
to all nine Stage2 attribute proofs at the same witness. The original
GodIsMaximalInBeing premise is still used here for the global uniqueness
attribute (the alternative CATHOLICISM-STAGES-ONE-TWO-Q11-NATURE does without it); no converse of the nominal definition is inferred. Philosophical
source premises and ClassicalAttributesSuffice remain open. -/
theorem uniqueClassicalGodExists (σ : Signature) {Respect : Type} {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ := by
  -- Retain the first mover and its maximality; the older Stage1 conclusion
  -- existentially forgets maximality, so compose its verified components here.
  have hFirstWay := TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia.primaVia
    MovedIn MovesIn InPotency InAct MovesAsMoved
    hSense hPotency hAct hReduction hNotBoth hPerSe hRegress
  have hExists : ThereIsAFirstUnmovedMover MovedIn MovesIn := by
    cases hExcludedMiddle with
    | inl h => exact h
    | inr hNone => exact absurd hNone hFirstWay
  obtain ⟨f, hf⟩ := hExists
  obtain ⟨m, hm, _⟩ := TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
    InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus
  have hNamed :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription
      InAct MoreIn CausesIn esse ComponentOf PriorSimply σ.IsGod hGenus hCauseMore hEM hBeing
      hPerfections hNoComponent hFirstBeing hFull
  have hSame := TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsMaximeEns.firstMoverIsMaximeEns
    MovedIn MovesIn InAct MoreIn CausesIn esse σ.IsGod hGenus hAct hBeing hNamed hApplied hEM
    f hf m hm
  have hfMax : IsMaximumIn InAct MoreIn esse f := hSame.symm ▸ hm
  have hfGod : σ.IsGod f := hNamed f hfMax
  -- This local predicate is the domain of the generic attribute theorems;
  -- it does not redefine σ.IsGod or supply its missing naming converse.
  let Maximal : σ.Being → Prop := IsMaximumIn InAct MoreIn esse
  have hIdentity : GodIsMaximalInBeing Maximal InAct MoreIn esse := fun _ h => h
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple
    Maximal Composite InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore f hfMax
  have hPerfect := TruthCore.Results.Case.Catholicism.StageTwo.GodIsPerfect.godIsPerfect
    Maximal InAct MoreIn CausesIn esse hIdentity hGenus hBeing hPreexist hEM f hfMax
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    Maximal InAct GoodIn MoreIn CausesIn esse hIdentity hGenus hBeing hGoodness hPerfections f hfMax
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    Maximal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth f hfMax
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal
    Maximal Eternal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth
    hEternity f hfMax
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite
    Maximal Composite ComposedOfMatterAndForm Infinite essenceOf esseOf InAct MoreIn CausesIn esse
    hIdentity hUniting hCauseMore hKinds hEM hInfinity f hfMax
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    Maximal Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial f hfMax
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill
    Maximal Composite ComposedOfMatterAndForm HasIntellect HasWill ComponentOf PriorSimply
    essenceOf esseOf InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent
    hFirstBeing hImmaterial hWillFollows f hfMax
  -- Only the ninth attribute uses the original universal naming premise.
  -- Uniqueness of maxima is not used to exclude another nonmaximal IsGod.
  have hOne := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne.godIsOne
    σ.IsGod InAct MoreIn CausesIn esse hMaximal hGenus hCauseMore hEM f hfGod
  -- The checked bridge equivalence groups only attributes of this same witness.
  have hField := classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill hSuffice f
    ⟨hSimple, hPerfect, hGood, hOne, hInfinite, hImmutable, hEternal, hIntellect, hWill⟩
  exact ⟨f, hfGod, hOne, hField⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwo

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromPrimaViaWithClassicalAttributes
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The designated root route composes a single named, unique and attributed
Stage1/Stage2 witness with the original skeleton. It derives the old
GodHasClassicalAttributes input rather than assuming it independently. The
revelation, historical and teaching-authority premises remain open, so the
historical end is still a structural transcription, not case closure. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hWitness := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwo.uniqueClassicalGodExists
    σ MovedIn MovesIn InPotency InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hSense hPotency hAct hReduction hNotBoth hPerSe hRegress hExcludedMiddle
    hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing
    hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows
  obtain ⟨g, hg, hOne, hAttributes⟩ := hWitness
  have hAllAttributes : GodHasClassicalAttributes σ := by
    intro other hOther
    have hSame : other = g := hOne other hOther
    exact hSame.symm ▸ hAttributes
  -- Consume the original skeleton theorem; no church/Creed deduction is restated.
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ ⟨g, hg⟩
    hAllAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromEfficientRegressWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromEfficientRegressWithClassicalAttributes
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Compose the existing efficient-cause regress transfer and excluded-middle
instance into the connected Stage1/Stage2 root proof. The philosophical source
premises, naming converse, revelation/history and teaching-authority bridges
remain open; the historical end is still a structural transcription. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes
    (σ : Signature) {Respect Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hMoverRegress :=
    TruthCore.Results.Aquinas.SummaTheologiae.MoverRegressFromCauseRegress.moverRegressFromCauseRegress
      MovesAsMoved CausesAsCaused hCauseRegress hLink
  have hMoverExistsOrNot :=
    TruthCore.Results.Case.Catholicism.FirstUnmovedMoverExistsOrNotFromEm.firstUnmovedMoverExistsOrNotFromExcludedMiddle
      MovedIn MovesIn hEM
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes
    σ MovedIn MovesIn InPotency InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hSense hPotency hAct hReduction hNotBoth hPerSe hMoverRegress hMoverExistsOrNot
    hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing
    hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromEfficientRegressWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-EFFICIENT-REGRESS-WITH-CLASSICAL-ATTRIBUTES`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes (σ : Signature)
    {Respect Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromEfficientRegressWithClassicalAttributes.catholicismFromEfficientRegressWithClassicalAttributes
    σ MovedIn MovesIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct
    GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn
    bonum verum nobile esse ComponentOf
    PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal
    HasIntellect HasWill essenceOf esseOf hSense
    hPotency hAct hReduction (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hPerSe
    hCauseRegress hLink hGrades hApproach hTrue
    hGenus hBeing hCauseMore hEM hPerfections
    hNoComponent hFirstBeing hFull hApplied hSuffice
    hMaximal hUniting hPreexist hGoodness hPrior
    hKinds hInfinity hEternity hImmaterial hWillFollows
    hRevelation hJesus hFounded hCatholic hDivineFounding
    hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesIdentity
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Separate sufficient logical floor: decidable equality on Being and Principle.
No full excluded middle, choice, or necessity/minimality assertion.
Conditional assembly at one being. The nine derived predicates imply the
primitive field only under the explicit open sufficiency premise; the
God-to-maximality naming converse is retained. This universal conditional
supplies no existence witness. -/
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  -- Identity decisions on Being suffice for uniqueness of maxima.
  have hOne : GodIsOne σ.IsGod := by
    intro g hg g' hg'
    by_cases hSame : g' = g
    · exact hSame
    · have hCause := hGenus esse g (hMaximal g hg) g' hSame (hMaximal g' hg').1
      exact ((hMaximal g' hg').2 g
        (hCauseMore g g' (fun h => hSame h.symm) hCause)).elim
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple σ.IsGod
    Composite InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore
  -- Same/other is a Being equality decision, not arbitrary excluded middle.
  have hPerfect : GodIsPerfect σ.IsGod InAct := by
    intro g hg x r hx
    by_cases hSame : x = g
    · exact hSame ▸ hx
    · exact hPreexist g x r (hGenus esse g (hMaximal g hg) x hSame (hBeing x r hx)) hx
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    σ.IsGod InAct GoodIn MoreIn CausesIn esse hMaximal hGenus hBeing hGoodness hPerfections
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    σ.IsGod InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal σ.IsGod
    Eternal InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth hEternity
  -- A separate Principle identity decision recovers positive esse/essence identity.
  have hInfinite : GodIsInfinite σ.IsGod Infinite := by
    intro g hg
    have hOwnEsse : esseOf g = essenceOf g := by
      by_cases hSame : esseOf g = essenceOf g
      · exact hSame
      · exact (hSimple g hg ((hKinds g).2 hSame)).elim
    exact hInfinity g hOwnEsse
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    σ.IsGod Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill σ.IsGod Composite
    ComposedOfMatterAndForm HasIntellect HasWill ComponentOf PriorSimply essenceOf esseOf InAct MoreIn
    CausesIn esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing hImmaterial
    hWillFollows
  -- INF-STAGE2-CLASSICAL-ATTRIBUTES-ALL
  intro g hg
  exact classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill hSuffice g
    ⟨hSimple g hg, hPerfect g hg, hGood g hg, hOne g hg, hInfinite g hg,
      hImmutable g hg, hEternal g hg, hIntellect g hg, hWill g hg⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwoIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StagesOneTwoIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Separate sufficient equality-decision interface. All nonlogical premises remain open.
No existence follows from naming or identifying supplied witnesses. No necessity,
minimality, strict-strength or philosophical-discharge claim. The historical
end, where present, retains the existing structural transcription. -/
theorem uniqueClassicalGodExists (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ := by
  -- Retain the first mover and its maximality; the older Stage1 conclusion
  -- existentially forgets maximality, so compose its verified components here.
  have hFirstWay := TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia.primaVia
    MovedIn MovesIn InPotency InAct MovesAsMoved
    hSense hPotency hAct hReduction hNotBoth hPerSe hRegress
  have hExists : ThereIsAFirstUnmovedMover MovedIn MovesIn := by
    cases hExcludedMiddle with
    | inl h => exact h
    | inr hNone => exact absurd hNone hFirstWay
  obtain ⟨f, hf⟩ := hExists
  obtain ⟨m, hm, _⟩ := TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
    InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus
  have hNamed :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity.maximeEnsIsGodViaFullDescription
      InAct MoreIn CausesIn esse ComponentOf PriorSimply σ.IsGod hGenus hCauseMore hBeing
      hPerfections hNoComponent hFirstBeing hFull
  have hSame := TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsMaximeEnsIdentity.firstMoverIsMaximeEns
    MovedIn MovesIn InAct MoreIn CausesIn esse σ.IsGod hGenus hAct hBeing hNamed hApplied
    f hf m hm
  have hfMax : IsMaximumIn InAct MoreIn esse f := hSame.symm ▸ hm
  have hfGod : σ.IsGod f := hNamed f hfMax
  -- The attribute interface matches the retained original hMaximal premise.
  -- It is applied at f, with σ.IsGod unchanged throughout.
  have hAttributes :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesIdentity.godHasClassicalAttributes
      σ InPotency InAct GoodIn MoreIn CausesIn esse ComponentOf PriorSimply Composite
      ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf
      hSuffice hMaximal hGenus hCauseMore hUniting hBeing hPreexist hGoodness hPerfections
      hFirstBeing hPrior hNotBoth hKinds hInfinity hEternity hNoComponent hImmaterial hWillFollows
  have hOne : IsTheOneGod σ.IsGod f := by
    intro g hg
    exact (TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsMaximeEnsIdentity.firstMoverIsMaximeEns
      MovedIn MovesIn InAct MoreIn CausesIn esse σ.IsGod hGenus hAct hBeing hNamed hApplied
      f hf g (hMaximal g hg)).symm
  exact ⟨f, hfGod, hOne, hAttributes f hfGod⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwoIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromPrimaViaWithClassicalAttributesIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Separate sufficient equality-decision interface. All nonlogical premises remain open.
No existence follows from naming or identifying supplied witnesses. No necessity,
minimality, strict-strength or philosophical-discharge claim. The historical
end, where present, retains the existing structural transcription. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hWitness := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwoIdentity.uniqueClassicalGodExists
    σ MovedIn MovesIn InPotency InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hSense hPotency hAct hReduction hNotBoth hPerSe hRegress hExcludedMiddle
    hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing
    hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows
  obtain ⟨g, hg, hOne, hAttributes⟩ := hWitness
  have hAllAttributes : GodHasClassicalAttributes σ := by
    intro other hOther
    have hSame : other = g := hOne other hOther
    exact hSame.symm ▸ hAttributes
  -- Consume the original skeleton theorem; no church/Creed deduction is restated.
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ ⟨g, hg⟩
    hAllAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromEfficientRegressWithClassicalAttributesIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Separate sufficient equality-decision interface. All nonlogical premises remain open.
No existence follows from naming or identifying supplied witnesses. No necessity,
minimality, strict-strength or philosophical-discharge claim. The historical
end, where present, retains the existing structural transcription. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes
    (σ : Signature) {Respect Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hMoverExistsOrNot : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hMoverRegress :=
    TruthCore.Results.Aquinas.SummaTheologiae.MoverRegressFromCauseRegress.moverRegressFromCauseRegress
      MovesAsMoved CausesAsCaused hCauseRegress hLink
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes
    σ MovedIn MovesIn InPotency InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hSense hPotency hAct hReduction hNotBoth hPerSe hMoverRegress hMoverExistsOrNot
    hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing
    hFull hApplied hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromEfficientRegressWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-EFFICIENT-REGRESS-WITH-CLASSICAL-ATTRIBUTES-IDENTITY`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromEfficientRegressWithClassicalAttributes (σ : Signature)
    {Respect Principle : Type}
    [DecidableEq σ.Being]
    [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved CausesAsCaused : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hCauseRegress : NoInfinitePerSeEfficientCauseSeriesReading CausesAsCaused)
    (hLink : PerSeMoverLinkIsPerSeCauseLinkReading MovesAsMoved CausesAsCaused)
    (hMoverExistsOrNot : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromEfficientRegressWithClassicalAttributesIdentity.catholicismFromEfficientRegressWithClassicalAttributes
    σ MovedIn MovesIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct
    GoodIn MovesAsMoved CausesAsCaused MoreIn CausesIn
    bonum verum nobile esse ComponentOf
    PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal
    HasIntellect HasWill essenceOf esseOf hSense
    hPotency hAct hReduction (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hPerSe
    hCauseRegress hLink hMoverExistsOrNot hGrades hApproach
    hTrue hGenus hBeing hCauseMore hPerfections
    hNoComponent hFirstBeing hFull hApplied hSuffice
    hMaximal hUniting hPreexist hGoodness hPrior
    hKinds hInfinity hEternity hImmaterial hWillFollows
    hRevelation hJesus hFounded hCatholic hDivineFounding
    hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromEfficientRegressWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Stage 1, "God exists", with the skeleton's `IsGod` linked to the *Summa*'s
God through the fuller nominal definition (owner decisions on #143,
2026-10-24). The predicate the fuller definition applies is `IsGod` itself: a
being that meets what the name signifies is God in the proper sense (q.2 a.2
ad 2, q.13 a.8 ad 2). The bare identification premise
`UniquePureActFirstMoverIsGod`, the pure-act bridges and q.11 a.3 are not
used.

There is a first mover moved by none (the *prima via* and the excluded-middle
instance). There is something maximal in being (the *quarta via*). The maximum
in being is God by version (a) of the discharge
(`AQUINAS-ST-I-Q2-A3-MAXIME-ENS-IS-GOD-VIA-FULL-DESCRIPTION`). The first mover
is that maximum (`AQUINAS-ST-I-Q2-A3-FIRST-MOVER-IS-MAXIME-ENS`). So the first
mover is God. -/
theorem stageOneViaFullDescription {Being : Type} {Respect : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (IsGod : Being → Prop)
    (hFirstWay : FirstUnmovedMoverCannotBeLackingReading MovedIn MovesIn)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hInAct : MovesOnlyAsInActReading MovesIn InAct)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse IsGod) :
    GodExists IsGod := by
  -- INF-CATHOLICISM-STAGE1-FIRST-UNMOVED-MOVER-EXISTS (disjunctive syllogism)
  have hExists : ThereIsAFirstUnmovedMover MovedIn MovesIn := by
    cases hExcludedMiddle with
    | inl h => exact h
    | inr hNone => exact absurd hNone hFirstWay
  obtain ⟨f, hf⟩ := hExists
  -- INF-AQUINAS-ST-I-Q2-A3-QUARTA-VIA (result AQUINAS-ST-I-Q2-A3-QUARTA-VIA)
  obtain ⟨m, hMax, _⟩ := TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia InAct MoreIn CausesIn bonum verum nobile esse
    hGrades hApproach hTrue hGenus
  -- INF-AQUINAS-MAXIME-ENS-IS-GOD-VIA-FULL-DESCRIPTION (result, version (a))
  have hGod : MaximeEnsIsGod InAct MoreIn esse IsGod :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription InAct MoreIn CausesIn
      esse ComponentOf PriorSimply IsGod hGenus hCauseMore hEM hBeing hPerfections hNoComponent
      hFirstBeing hFull
  -- INF-AQUINAS-FIRST-MOVER-IS-MAXIME-ENS (result AQUINAS-ST-I-Q2-A3-FIRST-MOVER-IS-MAXIME-ENS)
  have hSame : f = m :=
    TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsMaximeEns.firstMoverIsMaximeEns MovedIn MovesIn InAct MoreIn CausesIn esse IsGod
      hGenus hInAct hBeing hGod hApplied hEM f hf m hMax
  -- INF-CATHOLICISM-STAGE1-FIRST-MOVER-IS-GOD
  exact ⟨f, hSame ▸ hGod m hMax⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageOneViaFullDescription

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaViaFullDescription
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromPrimaViaViaFullDescription
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The root from the *prima via*, with stage 1 taken along the fuller nominal
definition (`CATHOLICISM-STAGE1-VIA-FULL-DESCRIPTION`): the skeleton's `IsGod` is
the predicate that definition applies. Composition of three verified results:
the *prima via*, stage 1 via the full description, and the skeleton. This is the
former designated root route (owner decision on #143, 2026-10-24), retained
unchanged when the same-witness Stage1/Stage2 composition became the route. Stages
2–6 and the bridges stay open, so like the other root compositions this is a
structural map. -/
theorem catholicismFromPrimaViaViaFullDescription (σ : Signature) {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  -- AQUINAS-ST-I-Q2-A3-PRIMA-VIA: the verified First Way result
  have hFirstWay : FirstUnmovedMoverCannotBeLackingReading MovedIn MovesIn :=
    primaVia MovedIn MovesIn InPotency InAct MovesAsMoved
      hSense hPotency hAct hReduction hNotBoth hPerSe hRegress
  -- CATHOLICISM-STAGE1-VIA-FULL-DESCRIPTION: the verified stage-1 result
  have hGod : GodExists σ.IsGod :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageOneViaFullDescription.stageOneViaFullDescription MovedIn MovesIn InAct MoreIn CausesIn bonum verum nobile esse
      ComponentOf PriorSimply σ.IsGod hFirstWay hExcludedMiddle hGrades hApproach hTrue hGenus hAct hBeing
      hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull hApplied
  -- CATHOLICISM-SKELETON: the verified skeleton result
  exact catholicismSkeleton σ hGod hAttributes hRevelation hJesus hFounded hCatholic
    hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaViaFullDescription

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaFullDescription
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-PRIMA-VIA-VIA-FULL-DESCRIPTION`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromPrimaViaViaFullDescription (σ : Signature)
    {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaViaFullDescription.catholicismFromPrimaViaViaFullDescription
    σ MovedIn MovesIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct
    MovesAsMoved MoreIn CausesIn bonum verum
    nobile esse ComponentOf PriorSimply hSense
    hPotency hAct hReduction (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hPerSe
    hRegress hExcludedMiddle hGrades hApproach hTrue
    hGenus hBeing hCauseMore hEM hPerfections
    hNoComponent hFirstBeing hFull hApplied hAttributes
    hRevelation hJesus hFounded hCatholic hDivineFounding
    hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaViaFullDescription

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageOneViaMaximeEns
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Case.Catholicism.StageOneFromPrimaVia
open TruthCore.Results.Aquinas.SummaTheologiae.OneFirstMoverViaMaximeEns
open TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGod
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageOneViaMaximeEns
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Stage 1 with its uniqueness step taken along the *maxime ens* route (#143,
2026-10-24). The first mover moved by none is unique because every such mover is
the *quarta via*'s maximal being (`AQUINAS-ST-I-Q2-A3-ONE-FIRST-MOVER-VIA-MAXIME-ENS`),
and the maximal being is God by the uniqueness of the maximum and the nominal
definition (`AQUINAS-ST-I-Q2-A3-MAXIME-ENS-IS-GOD`). The every-perfection bridge
and the plural-difference premise of q.11 a.3 are not used. The rest is
`CATHOLICISM-STAGE1-FROM-PRIMA-VIA`, applied unchanged.

`God` is the one the *Summa* calls God (q.105 a.5, q.13 a.8); `IsGod` is the
skeleton's predicate. They stay separate parameters: identifying them is the open
premise `UniquePureActFirstMoverIsGod`, as before. -/
theorem stageOneViaMaximeEns {Being : Type} {Respect : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (PureAct IsGod God : Being → Prop)
    (hFirstWay : FirstUnmovedMoverCannotBeLackingReading MovedIn MovesIn)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hInAct : MovesOnlyAsInActReading MovesIn InAct)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPureAct : FirstUnmovedMoverIsPureAct MovedIn MovesIn PureAct)
    (hIdentify : UniquePureActFirstMoverIsGod MovedIn MovesIn PureAct IsGod) :
    GodExists IsGod := by
  -- AQUINAS-ST-I-Q2-A3-MAXIME-ENS-IS-GOD: the maximal being is God
  have hGod : MaximeEnsIsGod InAct MoreIn esse God :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGod.maximeEnsIsGod InAct MoreIn CausesIn esse God hGenus hCauseMore hEM hName
  -- AQUINAS-ST-I-Q2-A3-ONE-FIRST-MOVER-VIA-MAXIME-ENS: uniqueness of the first mover
  have hUnique : AtMostOneFirstUnmovedMover MovedIn MovesIn :=
    oneFirstMoverViaMaximeEns MovedIn MovesIn InAct MoreIn CausesIn bonum verum nobile
      esse God hGrades hApproach hTrue hGenus hInAct hBeing hGod hApplied hEM
  -- CATHOLICISM-STAGE1-FROM-PRIMA-VIA
  exact stageOneFromPrimaVia MovedIn MovesIn PureAct IsGod hFirstWay hExcludedMiddle
    hUnique hPureAct hIdentify
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageOneViaMaximeEns

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaViaMaximeEns
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaMaximeEns
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromPrimaViaViaMaximeEns
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The root from the *prima via*, with stage 1's uniqueness taken along the
*maxime ens* route (`CATHOLICISM-STAGE1-VIA-MAXIME-ENS`) instead of q.11 a.3.
Composition of three verified results: the *prima via*, stage 1 via *maxime ens*,
and the skeleton. Stages 2–6, the bridges and the gap premises stay open, so like
`CATHOLICISM-FROM-PRIMA-VIA` this is a structural map. -/
theorem catholicismFromPrimaViaViaMaximeEns (σ : Signature) {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (PureAct God : σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPureAct : FirstUnmovedMoverIsPureAct MovedIn MovesIn PureAct)
    (hIdentify : UniquePureActFirstMoverIsGod MovedIn MovesIn PureAct σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  -- AQUINAS-ST-I-Q2-A3-PRIMA-VIA: the verified First Way result
  have hFirstWay : FirstUnmovedMoverCannotBeLackingReading MovedIn MovesIn :=
    primaVia MovedIn MovesIn InPotency InAct MovesAsMoved
      hSense hPotency hAct hReduction hNotBoth hPerSe hRegress
  -- CATHOLICISM-STAGE1-VIA-MAXIME-ENS: the verified stage-1 result
  have hGod : GodExists σ.IsGod :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageOneViaMaximeEns.stageOneViaMaximeEns MovedIn MovesIn InAct MoreIn CausesIn bonum verum nobile esse
      PureAct σ.IsGod God hFirstWay hExcludedMiddle hGrades hApproach hTrue hGenus hAct
      hBeing hCauseMore hName hApplied hEM hPureAct hIdentify
  -- CATHOLICISM-SKELETON: the verified skeleton result
  exact catholicismSkeleton σ hGod hAttributes hRevelation hJesus hFounded hCatholic
    hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaViaMaximeEns

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia
open TruthCore.Results.Case.Catholicism.StageOneViaMaximeEns
open TruthCore.Results.Case.Catholicism.Skeleton
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-PRIMA-VIA-VIA-MAXIME-ENS`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromPrimaViaViaMaximeEns (σ : Signature)
    {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (PureAct God : σ.Being → Prop)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPureAct : FirstUnmovedMoverIsPureAct MovedIn MovesIn PureAct)
    (hIdentify : UniquePureActFirstMoverIsGod MovedIn MovesIn PureAct σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaViaMaximeEns.catholicismFromPrimaViaViaMaximeEns
    σ MovedIn MovesIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct
    MovesAsMoved MoreIn CausesIn bonum verum
    nobile esse PureAct God hSense
    hPotency hAct hReduction (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hPerSe
    hRegress hExcludedMiddle hGrades hApproach hTrue
    hGenus hBeing hCauseMore hName hApplied
    hEM hPureAct hIdentify hAttributes hRevelation
    hJesus hFounded hCatholic hDivineFounding hOnlyTruth
    hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaViaMaximeEns

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-PRIMA-VIA-WITH-CLASSICAL-ATTRIBUTES`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributes.catholicismFromPrimaViaWithClassicalAttributes
    σ MovedIn MovesIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct
    GoodIn MovesAsMoved MoreIn CausesIn bonum
    verum nobile esse ComponentOf PriorSimply
    Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect
    HasWill essenceOf esseOf hSense hPotency
    hAct hReduction (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hPerSe hRegress
    hExcludedMiddle hGrades hApproach hTrue hGenus
    hBeing hCauseMore hEM hPerfections hNoComponent
    hFirstBeing hFull hApplied hSuffice hMaximal
    hUniting hPreexist hGoodness hPrior hKinds
    hInfinity hEternity hImmaterial hWillFollows hRevelation
    hJesus hFounded hCatholic hDivineFounding hOnlyTruth
    hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-PRIMA-VIA-WITH-CLASSICAL-ATTRIBUTES-IDENTITY`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromPrimaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    [DecidableEq σ.Being]
    [DecidableEq Principle]
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithClassicalAttributesIdentity.catholicismFromPrimaViaWithClassicalAttributes
    σ MovedIn MovesIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct
    GoodIn MovesAsMoved MoreIn CausesIn bonum
    verum nobile esse ComponentOf PriorSimply
    Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect
    HasWill essenceOf esseOf hSense hPotency
    hAct hReduction (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hPerSe hRegress
    hExcludedMiddle hGrades hApproach hTrue hGenus
    hBeing hCauseMore hPerfections hNoComponent hFirstBeing
    hFull hApplied hSuffice hMaximal hUniting
    hPreexist hGoodness hPrior hKinds hInfinity
    hEternity hImmaterial hWillFollows hRevelation hJesus
    hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithClassicalAttributesIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwoQ11
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StagesOneTwoQ11
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Distinct same-witness alternative: eight maximal-being attribute proofs
are unchanged; the ninth uses Q.11 a.3 individuation/nature equality instead of
the universal God-to-maximum bridge. All three sourced principles remain open. -/
theorem uniqueClassicalGodExists (σ : Signature) {Respect : Type} {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle) (deity : Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ := by
  -- Retain the first mover and its maximality; the older Stage1 conclusion
  -- existentially forgets maximality, so compose its verified components here.
  have hFirstWay := TruthCore.Results.Aquinas.SummaTheologiae.PrimaVia.primaVia
    MovedIn MovesIn InPotency InAct MovesAsMoved
    hSense hPotency hAct hReduction hNotBoth hPerSe hRegress
  have hExists : ThereIsAFirstUnmovedMover MovedIn MovesIn := by
    cases hExcludedMiddle with
    | inl h => exact h
    | inr hNone => exact absurd hNone hFirstWay
  obtain ⟨f, hf⟩ := hExists
  obtain ⟨m, hm, _⟩ := TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
    InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus
  have hNamed :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription
      InAct MoreIn CausesIn esse ComponentOf PriorSimply σ.IsGod hGenus hCauseMore hEM hBeing
      hPerfections hNoComponent hFirstBeing hFull
  have hSame := TruthCore.Results.Aquinas.SummaTheologiae.FirstMoverIsMaximeEns.firstMoverIsMaximeEns
    MovedIn MovesIn InAct MoreIn CausesIn esse σ.IsGod hGenus hAct hBeing hNamed hApplied hEM
    f hf m hm
  have hfMax : IsMaximumIn InAct MoreIn esse f := hSame.symm ▸ hm
  have hfGod : σ.IsGod f := hNamed f hfMax
  -- This local predicate is the domain of the generic attribute theorems;
  -- it does not redefine σ.IsGod or supply its missing naming converse.
  let Maximal : σ.Being → Prop := IsMaximumIn InAct MoreIn esse
  have hIdentity : GodIsMaximalInBeing Maximal InAct MoreIn esse := fun _ h => h
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple
    Maximal Composite InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore f hfMax
  have hPerfect := TruthCore.Results.Case.Catholicism.StageTwo.GodIsPerfect.godIsPerfect
    Maximal InAct MoreIn CausesIn esse hIdentity hGenus hBeing hPreexist hEM f hfMax
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    Maximal InAct GoodIn MoreIn CausesIn esse hIdentity hGenus hBeing hGoodness hPerfections f hfMax
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    Maximal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth f hfMax
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal
    Maximal Eternal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth
    hEternity f hfMax
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite
    Maximal Composite ComposedOfMatterAndForm Infinite essenceOf esseOf InAct MoreIn CausesIn esse
    hIdentity hUniting hCauseMore hKinds hEM hInfinity f hfMax
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    Maximal Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial f hfMax
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill
    Maximal Composite ComposedOfMatterAndForm HasIntellect HasWill ComponentOf PriorSimply
    essenceOf esseOf InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent
    hFirstBeing hImmaterial hWillFollows f hfMax
  have hOne := Q11NatureUniqueness.godIsOneFromNature σ.IsGod suppositumOf essenceOf deity
    hIndividual hNature hCommon f hfGod
  -- The checked bridge equivalence groups only attributes of this same witness.
  have hField := classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill hSuffice f
    ⟨hSimple, hPerfect, hGood, hOne, hInfinite, hImmutable, hEternal, hIntellect, hWill⟩
  exact ⟨f, hfGod, hOne, hField⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwoQ11

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithQ11Uniqueness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromPrimaViaWithQ11Uniqueness
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Alternative First-Way root composition through Q.11 nature uniqueness.
The selected route is untouched. This structurally derives the same attribute
bundle; historical/revelation/authority bridges remain open transcriptions. -/
theorem catholicismFromPrimaViaWithQ11Uniqueness (σ : Signature) {Respect : Type} {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle) (deity : Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn InPotency)
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hWitness := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StagesOneTwoQ11.uniqueClassicalGodExists
    σ MovedIn MovesIn InPotency InAct GoodIn MovesAsMoved MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf suppositumOf deity hSense hPotency hAct hReduction hNotBoth hPerSe hRegress hExcludedMiddle
    hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing
    hFull hApplied hSuffice hIndividual hNature hCommon hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows
  obtain ⟨g, hg, hOne, hAttributes⟩ := hWitness
  have hAllAttributes : GodHasClassicalAttributes σ := by
    intro other hOther
    have hSame : other = g := hOne other hOther
    exact hSame.symm ▸ hAttributes
  -- Consume the original skeleton theorem; no church/Creed deduction is restated.
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ ⟨g, hg⟩
    hAllAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithQ11Uniqueness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-PRIMA-VIA-WITH-Q11-UNIQUENESS`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromPrimaViaWithQ11Uniqueness (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MovesAsMoved : σ.Being → σ.Being → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle)
    (deity : Principle)
    (hSense : SomethingIsMovedReading MovedIn)
    (hPotency : MovedOnlyAsInPotencyReading MovedIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe))
    (hAct : MovesOnlyAsInActReading MovesIn InAct)
    (hReduction : ReducedOnlyByAMoverReading MovedIn MovesIn)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hPerSe : SecondMoversMoveOnlyAsMovedReading MovedIn MovesIn MovesAsMoved)
    (hRegress : NoInfinitePerSeMoverSeriesReading MovesAsMoved)
    (hExcludedMiddle : FirstUnmovedMoverExistsOrNot MovedIn MovesIn)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromPrimaViaWithQ11Uniqueness.catholicismFromPrimaViaWithQ11Uniqueness
    σ MovedIn MovesIn (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct
    GoodIn MovesAsMoved MoreIn CausesIn bonum
    verum nobile esse ComponentOf PriorSimply
    Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect
    HasWill essenceOf esseOf suppositumOf deity
    hSense hPotency hAct hReduction (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1)
    hPerSe hRegress hExcludedMiddle hGrades hApproach
    hTrue hGenus hBeing hCauseMore hEM
    hPerfections hNoComponent hFirstBeing hFull hApplied
    hSuffice hIndividual hNature hCommon hUniting
    hPreexist hGoodness hPrior hKinds hInfinity
    hEternity hImmaterial hWillFollows hRevelation hJesus
    hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromPrimaViaWithQ11Uniqueness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.QuartaViaClassicalWitness
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Shared witness step: any maximum in being that causes being in every other
being having being is, under the retained premises, the unique named God with
attributes. How that maximum was obtained is outside this lemma. -/
theorem uniqueClassicalGodFromMaximeEns (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hQuarta : MaximeEnsCausesBeingOfAllReading InAct MoreIn CausesIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ := by
  obtain ⟨m, hm, _⟩ := hQuarta
  have hNamed :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription
      InAct MoreIn CausesIn esse ComponentOf PriorSimply σ.IsGod hGenus hCauseMore hEM hBeing
      hPerfections hNoComponent hFirstBeing hFull
  have hmGod : σ.IsGod m := hNamed m hm
  -- This local predicate is the domain of the generic attribute theorems;
  -- it does not redefine σ.IsGod or supply its missing naming converse.
  let Maximal : σ.Being → Prop := IsMaximumIn InAct MoreIn esse
  have hIdentity : GodIsMaximalInBeing Maximal InAct MoreIn esse := fun _ h => h
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple
    Maximal Composite InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore m hm
  have hPerfect := TruthCore.Results.Case.Catholicism.StageTwo.GodIsPerfect.godIsPerfect
    Maximal InAct MoreIn CausesIn esse hIdentity hGenus hBeing hPreexist hEM m hm
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    Maximal InAct GoodIn MoreIn CausesIn esse hIdentity hGenus hBeing hGoodness hPerfections m hm
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    Maximal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth m hm
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal
    Maximal Eternal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth
    hEternity m hm
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite
    Maximal Composite ComposedOfMatterAndForm Infinite essenceOf esseOf InAct MoreIn CausesIn esse
    hIdentity hUniting hCauseMore hKinds hEM hInfinity m hm
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    Maximal Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial m hm
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill
    Maximal Composite ComposedOfMatterAndForm HasIntellect HasWill ComponentOf PriorSimply
    essenceOf esseOf InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent
    hFirstBeing hImmaterial hWillFollows m hm
  -- Only the ninth attribute uses the original universal naming premise.
  -- Uniqueness of maxima alone would not exclude another nonmaximal IsGod.
  have hOne := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne.godIsOne
    σ.IsGod InAct MoreIn CausesIn esse hMaximal hGenus hCauseMore hEM m hmGod
  -- The checked bridge equivalence groups only attributes of this same witness.
  have hField := classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill hSuffice m
    ⟨hSimple, hPerfect, hGood, hOne, hInfinite, hImmutable, hEternal, hIntellect, hWill⟩
  exact ⟨m, hmGod, hOne, hField⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.QuartaViaClassicalWitness
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Alternative witness from the Fourth Way's explicit four premises; no
maximum-existence or naming converse is added. Source premises remain open. -/
theorem uniqueClassicalGodFromQuartaViaExists (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ :=
  TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness.uniqueClassicalGodFromMaximeEns σ InPotency InAct GoodIn MoreIn CausesIn esse ComponentOf
    PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hNotBoth
    (TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
      InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus)
    hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull hSuffice hMaximal
    hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity hImmaterial hWillFollows
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromQuartaViaWithClassicalAttributes
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Alternative Fourth-Way route. The First-Way default is preserved. The
historical/teaching-authority end remains a structural transcription. -/
theorem catholicismFromQuartaViaWithClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hWitness := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness.uniqueClassicalGodFromQuartaViaExists
    σ InPotency InAct GoodIn MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hNotBoth hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections
    hNoComponent hFirstBeing hFull hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds
    hInfinity hEternity hImmaterial hWillFollows
  obtain ⟨g, hg, hOne, hAttributes⟩ := hWitness
  have hAllAttributes : GodHasClassicalAttributes σ := by
    intro other hOther
    have hSame : other = g := hOne other hOther
    exact hSame.symm ▸ hAttributes
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ ⟨g, hg⟩
    hAllAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-QUARTA-VIA-WITH-CLASSICAL-ATTRIBUTES`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromQuartaViaWithClassicalAttributes (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithClassicalAttributes.catholicismFromQuartaViaWithClassicalAttributes
    σ (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct GoodIn MoreIn
    CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite
    Eternal HasIntellect HasWill essenceOf esseOf
    (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hGrades hApproach hTrue hGenus
    hBeing hCauseMore hEM hPerfections hNoComponent
    hFirstBeing hFull hSuffice hMaximal hUniting
    hPreexist hGoodness hPrior hKinds hInfinity
    hEternity hImmaterial hWillFollows hRevelation hJesus
    hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithoutTruthBridge
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.FromQuartaViaWithoutTruthBridge
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Alternative Fourth-Way route without the premise that the maximally true is
maximally being: the maximum comes from `maximeEnsCausesBeingOfAll`. The source's
step through truth is bypassed, not refuted. The historical/teaching-authority
end remains a structural transcription. All listed premises remain open. -/
theorem catholicismFromQuartaViaWithoutTruthBridge (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hWitness := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.QuartaViaClassicalWitness.uniqueClassicalGodFromMaximeEns
    σ InPotency InAct GoodIn MoreIn CausesIn esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hNotBoth
    (TruthCore.Results.Aquinas.SummaTheologiae.QuartaViaMaximumInBeing.maximeEnsCausesBeingOfAll
      InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hGenus hBeing hEM)
    hGenus hBeing hCauseMore hEM hPerfections
    hNoComponent hFirstBeing hFull hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds
    hInfinity hEternity hImmaterial hWillFollows
  obtain ⟨g, hg, hOne, hAttributes⟩ := hWitness
  have hAllAttributes : GodHasClassicalAttributes σ := by
    intro other hOther
    have hSame : other = g := hOne other hOther
    exact hSame.symm ▸ hAttributes
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ ⟨g, hg⟩
    hAllAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithoutTruthBridge

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AdoptedPotency
open TruthCore.Results.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Adopted-potency specialization of `CATHOLICISM-FROM-QUARTA-VIA-WITHOUT-TRUTH-BRIDGE`. Every occurrence of the old
potency parameter, including immutability, priority and sufficiency, is uniformly
`CanBe x r ∧ ¬ InAct x r`. The generic frozen Challenge is retained. F1 supplies
non-overlap; all other original hypotheses retain their existing scope. -/
theorem catholicismFromQuartaViaWithoutTruthBridge (σ : Signature)
    {Respect : Type}
    {Principle : Type}
    (CanBe InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hF1 : TruthCore.Logic.CaseNonContradiction.CasePredicateNonContradiction.{1, 1})
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe)) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ):
    CatholicismTrue σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.FromQuartaViaWithoutTruthBridge.catholicismFromQuartaViaWithoutTruthBridge
    σ (TruthCore.Latin.Aquinas.SummaTheologiae.AdoptedPotency.InPotency InAct CanBe) InAct GoodIn MoreIn
    CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite
    Eternal HasIntellect HasWill essenceOf esseOf
    (TruthCore.Results.Aquinas.SummaTheologiae.AdoptedPotencyNonOverlap.nonOverlap InAct CanBe hF1) hGrades hApproach hGenus hBeing
    hCauseMore hEM hPerfections hNoComponent hFirstBeing
    hFull hSuffice hMaximal hUniting hPreexist
    hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows hRevelation hJesus hFounded
    hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AdoptedPotency.FromQuartaViaWithoutTruthBridge

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributeHubConnections
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse (PerfectInFrame)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributeHubConnections
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Use the independently derived unity, perfection and goodness at each God
candidate. Derive the other six attributes using the existing stage-two proofs
and the potency-free first-being proposition for this frame. -/
theorem attributesFromSeparateProofs (σ : Signature) {W T Respect Principle : Type}
    (F : GradesFrame W σ.Being T Respect)
    (InPotency GoodIn : σ.Being → Respect → Prop)
    (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect F.InAct)
      (IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod F.InAct F.MoreIn F.esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite F.CausesIn F.esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing F.InAct F.MoreIn F.esse F.PriorSimply)
    (hNoPotency : FirstBeingIsInNoWayInPotencyReading InPotency F.PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading MatterForm HasIntellect ComponentOf)
    (hWill : WillFollowsIntellectReading HasIntellect HasWill)
    (hOne : GodIsOne σ.IsGod)
    (hPerfect : PerfectInFrame F σ.IsGod)
    (hGood : GodIsSupremelyGood σ.IsGod F.InAct GoodIn F.CausesIn F.esse) :
    GodHasClassicalAttributes σ := by
  intro g hg
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple σ.IsGod Composite F.InAct F.MoreIn
    F.CausesIn F.esse hMaximal hUniting hCauseMore g hg
  have hImmutable := hNoPotency g (hFirstBeing g (hMaximal g hg))
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite σ.IsGod Composite MatterForm
    Infinite essenceOf esseOf F.InAct F.MoreIn F.CausesIn F.esse
    hMaximal hUniting hCauseMore hKinds hEM hInfinity g hg
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect σ.IsGod Composite MatterForm
    HasIntellect ComponentOf F.PriorSimply essenceOf esseOf F.InAct F.MoreIn F.CausesIn F.esse
    hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing hImmaterial g hg
  exact classicalAttributesFromNine σ _ _ _ _ _ _ _ _ _ hSuffice g
    ⟨hSimple, hPerfect g hg, hGood g hg, hOne g hg, hInfinite, hImmutable,
      hEternity g hImmutable, hIntellect, hWill g hIntellect⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributeHubConnections

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem finishSix (σ : Signature) {W T Respect : Type} {Principle : Type}
    (F : GradesFrame W σ.Being T Respect)
    (InPotency GoodIn : σ.Being → Respect → Prop)
    (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect F.InAct)
      (IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod F.InAct F.MoreIn F.esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite F.CausesIn F.esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing F.InAct F.MoreIn F.esse F.PriorSimply)
    (hPrior : ClassicalAttributesLocalLogic.IndependentPriority F.InAct InPotency F.PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading F.InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hOne : GodIsOne σ.IsGod) (hPerfect : PerfectInFrame F σ.IsGod)
    (hGood : GodIsSupremelyGood σ.IsGod F.InAct GoodIn F.CausesIn F.esse) :
    GodHasClassicalAttributes σ := by
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple σ.IsGod
    Composite F.InAct F.MoreIn F.CausesIn F.esse hMaximal hUniting hCauseMore
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    σ.IsGod InPotency F.InAct F.MoreIn F.esse F.PriorSimply hMaximal hFirstBeing hPrior hNotBoth
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal σ.IsGod
    Eternal InPotency F.InAct F.MoreIn F.esse F.PriorSimply hMaximal hFirstBeing hPrior hNotBoth hEternity
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite
    σ.IsGod Composite ComposedOfMatterAndForm Infinite essenceOf esseOf F.InAct F.MoreIn F.CausesIn F.esse
    hMaximal hUniting hCauseMore hKinds hEM hInfinity
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    σ.IsGod Composite ComposedOfMatterAndForm HasIntellect ComponentOf F.PriorSimply essenceOf esseOf
    F.InAct F.MoreIn F.CausesIn F.esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill σ.IsGod Composite
    ComposedOfMatterAndForm HasIntellect HasWill ComponentOf F.PriorSimply essenceOf esseOf F.InAct F.MoreIn
    F.CausesIn F.esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing hImmaterial
    hWillFollows
  exact fromNine σ F GoodIn Composite Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill
    hSuffice hSimple hPerfect hGood hOne hInfinite hImmutable hEternal hIntellect hWill
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem fromGodCause (σ : Signature) {W T Respect : Type} {Principle : Type}
    (F : GradesFrame W σ.Being T Respect)
    (InPotency GoodIn : σ.Being → Respect → Prop)
    (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect F.InAct)
      (IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod F.InAct F.MoreIn F.esse)
    (hCause : GodCausesBeingOfAllOthers σ.IsGod F.CausesIn F.esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite F.CausesIn F.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn F.InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection F.InAct F.CausesIn F.esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing F.InAct F.MoreIn F.esse F.PriorSimply)
    (hPrior : ClassicalAttributesLocalLogic.IndependentPriority F.InAct InPotency F.PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading F.InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  have hOne := TruthCore.Results.Case.Catholicism.GodIsOneFromEsse.oneFromGodMaximal
    σ.IsGod F.InAct F.MoreIn F.CausesIn F.esse hMaximal
    (fun m hm c hn hc => hm.2 c (hCauseMore c m hn hc)) hCause hEM
  have hPerfect := perfectFromGodCause F σ.IsGod hCause hPreexist hEM
  have hGood := goodFromGodCause F σ.IsGod GoodIn hCause hMaximal hGoodness hPerfections
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.finishSix σ F InPotency GoodIn ComponentOf Composite ComposedOfMatterAndForm Infinite
    Eternal HasIntellect HasWill essenceOf esseOf hSuffice hMaximal hCauseMore hEM hUniting
    hFirstBeing hPrior hNotBoth hKinds hInfinity hEternity hNoComponent hImmaterial hWillFollows
    hOne hPerfect hGood
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
/-- Re-routed sibling (#1517): the hypothesis `hAscent` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem namedSource {W B T R : Type} (F : GradesFrame W B T R) (IsGod : B → Prop)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hMax : GodIsMaximalInBeing IsGod F.InAct F.MoreIn F.esse)
    (hAscent : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : ExcludedMiddle) :
    ∃ m, (∀ g, IsGod g → g = m) ∧ CausesAllInGenus F.InAct F.CausesIn F.esse m := by
  obtain ⟨m, _, hAll⟩ := hSource
  refine ⟨m, ?_, hAll⟩
  intro g hg
  rcases hEM (g = m) with he | hn
  · exact he
  · have hm := hMax g hg
    exact (hm.2 m (hAscent m g (Ne.symm hn) (hAll g hn hm.1))).elim
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
/-- Re-routed sibling (#1517): the hypothesis `hAscent` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem goodFromSource {W B T R : Type} (F : GradesFrame W B T R) (IsGod : B → Prop)
    (GoodIn : B → R → Prop)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hMax : GodIsMaximalInBeing IsGod F.InAct F.MoreIn F.esse)
    (hAscent : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hGood : GoodnessIsActualityReading GoodIn F.InAct)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse) :
    GodIsSupremelyGood IsGod F.InAct GoodIn F.CausesIn F.esse := by
  obtain ⟨m, hPin, hAll⟩ := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.namedSource F IsGod hSource hMax hAscent hEM
  intro g hg
  obtain rfl := hPin g hg
  exact ⟨(hGood g F.esse).mpr (hMax g hg).1,
    fun x r hn hx => hTransfer g hAll x r hn (hAll x hn (hBeing x r hx)) hx⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
/-- Re-routed sibling (#1517): the hypothesis `hAscent` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem oneFromSource {W B T R : Type} (F : GradesFrame W B T R) (IsGod : B → Prop)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hMax : GodIsMaximalInBeing IsGod F.InAct F.MoreIn F.esse)
    (hAscent : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : ExcludedMiddle) : GodIsOne IsGod := by
  obtain ⟨_, hPin, _⟩ := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.namedSource F IsGod hSource hMax hAscent hEM
  intro g hg k hk
  exact (hPin k hk).trans (hPin g hg).symm
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
/-- Re-routed sibling (#1517): the hypothesis `hAscent` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem perfectFromSource {W B T R : Type} (F : GradesFrame W B T R) (IsGod : B → Prop)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hMax : GodIsMaximalInBeing IsGod F.InAct F.MoreIn F.esse)
    (hAscent : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hPre : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse) : PerfectInFrame F IsGod := by
  obtain ⟨m, hPin, hAll⟩ := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.namedSource F IsGod hSource hMax hAscent hEM
  intro g hg x r hx
  obtain rfl := hPin g hg
  rcases hEM (x = g) with he | hn
  · exact he ▸ hx
  · exact hPre g x r (hAll x hn (hBeing x r hx)) hx
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse
open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.AttributesFromEsse
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.AttributesFromEsse
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem fromSource (σ : Signature) {W T Respect : Type} {Principle : Type}
    (F : GradesFrame W σ.Being T Respect)
    (InPotency GoodIn : σ.Being → Respect → Prop)
    (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect F.InAct)
      (IsSupremelyGood F.InAct GoodIn F.CausesIn F.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod F.InAct F.MoreIn F.esse)
    (hSource : MaximeEnsCausesBeingOfAllReading F.InAct F.MoreIn F.CausesIn F.esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing F.CausesIn F.MoreIn F.esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite F.CausesIn F.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn F.InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection F.InAct F.CausesIn F.esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing F.InAct F.MoreIn F.esse F.PriorSimply)
    (hPrior : ClassicalAttributesLocalLogic.IndependentPriority F.InAct InPotency F.PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading F.InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf F.PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  have hOne := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.oneFromSource F σ.IsGod hSource hMaximal hCauseMore hEM
  have hPerfect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.perfectFromSource F σ.IsGod hSource hMaximal hCauseMore hEM hBeing hPreexist
  have hGood := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.goodFromSource F σ.IsGod GoodIn hSource hMaximal hCauseMore hEM hBeing hGoodness
    (fun c _ x r _ => hPerfections c x r)
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse.finishSix σ F InPotency GoodIn ComponentOf Composite ComposedOfMatterAndForm Infinite
    Eternal HasIntellect HasWill essenceOf esseOf hSuffice hMaximal hCauseMore hEM hUniting
    hFirstBeing hPrior hNotBoth hKinds hInfinity hEternity hNoComponent hImmaterial hWillFollows
    hOne hPerfect hGood
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.AttributesFromEsse

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.MaximalBeingCauseExclusion
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: A distinct cause would be more in being, contradicting maximality. -/
theorem maximumHasNoDistinctEsseCause {Being Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse) :
    MaximumHasNoDistinctEsseCause InAct MoreIn CausesIn esse := by
  intro m hMax c hDistinct hCause
  exact hMax.2 c (hCauseMore c m hDistinct hCause)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.MaximalBeingCauseExclusion
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The imported fourth-way theorem supplies the very witness to which the
causal-comparison exclusion applies. No maximum-existence premise is added. -/
theorem quartaViaWitness {Being Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse) :
    MaximalCauseWithNoDistinctEsseCause InAct MoreIn CausesIn esse := by
  obtain ⟨m, hMax, hCauses⟩ :=
    TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
      InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus
  exact ⟨m, hMax, hCauses,
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion.maximumHasNoDistinctEsseCause InAct MoreIn CausesIn esse hCauseMore m hMax⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.MaximalBeingCauseExclusion

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributes
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributes
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Stage 2 (owner decision on #143, 2026-10-24): God has the classical
attributes. The open one-way bridge (motivated by *Dei Filius* ch. 1) needs nine attributes.
Four are derived for whatever is God, through its being maximal in being: one,
simple, perfect and supremely good. The other five are open premises, each
supported by *Dei Filius* ch. 1, as inputs to this result. Later compositions derive them separately. No existence of God or converse from the primitive attributes field is concluded. -/
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type}
    (InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (Composite Infinite Immutable Eternal HasIntellect HasWill : σ.Being → Prop)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite Immutable Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hInfinite : GodIsInfinite σ.IsGod Infinite)
    (hImmutable : GodIsImmutable σ.IsGod Immutable)
    (hEternal : GodIsEternal σ.IsGod Eternal)
    (hIntellect : GodHasIntellect σ.IsGod HasIntellect)
    (hWill : GodHasWill σ.IsGod HasWill) :
    GodHasClassicalAttributes σ := by
  -- STAGE2-GOD-IS-ONE, -SIMPLE, -PERFECT, -SUPREMELY-GOOD: the four derived attributes
  have hOne := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne.godIsOne σ.IsGod InAct MoreIn CausesIn esse hMaximal hGenus
    hCauseMore hEM
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple σ.IsGod Composite InAct MoreIn CausesIn esse
    hMaximal hUniting hCauseMore
  have hPerfect := TruthCore.Results.Case.Catholicism.StageTwo.GodIsPerfect.godIsPerfect σ.IsGod InAct MoreIn CausesIn esse
    hMaximal hGenus hBeing hPreexist hEM
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood σ.IsGod InAct GoodIn MoreIn
    CausesIn esse hMaximal hGenus hBeing hGoodness hPerfections
  -- INF-STAGE2-CLASSICAL-ATTRIBUTES: with the five open attributes, the open one-way bridge
  intro g hg
  exact classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite Immutable Eternal HasIntellect HasWill hSuffice g
    ⟨hSimple g hg, hPerfect g hg, hGood g hg, hOne g hg, hInfinite g hg,
      hImmutable g hg, hEternal g hg, hIntellect g hg, hWill g hg⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributes

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Same conclusion and eighteen nonlogical inputs; only the explicit local fragment is added. -/
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hLocal : TruthCore.Case.Catholicism.ClassicalAttributesLocalLogic.LocalLogic σ.IsGod InAct esseOf essenceOf)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  -- Equality tests are restricted to actual beings against a God candidate.
  have hOne : GodIsOne σ.IsGod := by
    intro g hg g' hg'
    cases (hLocal g hg).1 g' esse (hMaximal g' hg').1 with
    | inl hSame =>
      exact hSame
    | inr hSame =>
      have hCause := hGenus esse g (hMaximal g hg) g' hSame (hMaximal g' hg').1
      exact ((hMaximal g' hg').2 g
        (hCauseMore g g' (fun h => hSame h.symm) hCause)).elim
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple σ.IsGod
    Composite InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore
  -- Same/other is a Being equality decision, not arbitrary excluded middle.
  have hPerfect : GodIsPerfect σ.IsGod InAct := by
    intro g hg x r hx
    cases (hLocal g hg).1 x r hx with
    | inl hSame => exact hSame ▸ hx
    | inr hSame => exact hPreexist g x r (hGenus esse g (hMaximal g hg) x hSame (hBeing x r hx)) hx
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    σ.IsGod InAct GoodIn MoreIn CausesIn esse hMaximal hGenus hBeing hGoodness hPerfections
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    σ.IsGod InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal σ.IsGod
    Eternal InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth hEternity
  -- Stability of this equality suffices; no Principle-wide decision is used.
  have hInfinite : GodIsInfinite σ.IsGod Infinite := by
    intro g hg
    have hOwnEsse : esseOf g = essenceOf g := by
      apply (hLocal g hg).2
      intro hDifferent
      exact hSimple g hg ((hKinds g).2 hDifferent)
    exact hInfinity g hOwnEsse
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    σ.IsGod Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill σ.IsGod Composite
    ComposedOfMatterAndForm HasIntellect HasWill ComponentOf PriorSimply essenceOf esseOf InAct MoreIn
    CausesIn esse hMaximal hUniting hCauseMore hKinds hNoComponent hFirstBeing hImmaterial
    hWillFollows
  -- INF-STAGE2-CLASSICAL-ATTRIBUTES-ALL
  intro g hg
  exact classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill hSuffice g
    ⟨hSimple g hg, hPerfect g hg, hGood g hg, hOne g hg, hInfinite g hg,
      hImmutable g hg, hEternal g hg, hIntellect g hg, hWill g hg⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. -/
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : TruthCore.Case.Catholicism.ClassicalAttributesLocalLogic.MaximumCausesAll InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hLocal : TruthCore.Case.Catholicism.ClassicalAttributesLocalLogic.LocalLogic σ.IsGod InAct esseOf essenceOf)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : TruthCore.Case.Catholicism.ClassicalAttributesLocalLogic.IndependentPriority InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect
      ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    GodHasClassicalAttributes σ := by
  exact TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.godHasClassicalAttributes
    σ InPotency InAct GoodIn MoreIn CausesIn esse ComponentOf PriorSimply Composite
    ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf
    hSuffice hMaximal hGenus hCauseMore hLocal hUniting hBeing hPreexist hGoodness
    hPerfections hFirstBeing hPrior hNotBoth hKinds hInfinity hEternity hNoComponent
    hImmaterial hWillFollows
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesLocalLogic.Registration

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StageTwo
open TruthCore.Results.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Stage 2 through group 2: seven of the nine attributes of the definitional
bridge are derived (one, simple, perfect, supremely good, infinite, immutable,
eternal); intellect and will stay open premises until group 3. -/
theorem godHasClassicalAttributes (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hIntellect : GodHasIntellect σ.IsGod HasIntellect)
    (hWill : GodHasWill σ.IsGod HasWill) :
    GodHasClassicalAttributes σ := by
  have hOne := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsOne.godIsOne σ.IsGod InAct MoreIn
    CausesIn esse hMaximal hGenus hCauseMore hEM
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple σ.IsGod
    Composite InAct MoreIn CausesIn esse hMaximal hUniting hCauseMore
  have hPerfect := TruthCore.Results.Case.Catholicism.StageTwo.GodIsPerfect.godIsPerfect σ.IsGod
    InAct MoreIn CausesIn esse hMaximal hGenus hBeing hPreexist hEM
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    σ.IsGod InAct GoodIn MoreIn CausesIn esse hMaximal hGenus hBeing hGoodness hPerfections
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    σ.IsGod InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal σ.IsGod
    Eternal InPotency InAct MoreIn esse PriorSimply hMaximal hFirstBeing hPrior hNotBoth hEternity
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite
    σ.IsGod Composite ComposedOfMatterAndForm Infinite essenceOf esseOf InAct MoreIn CausesIn esse
    hMaximal hUniting hCauseMore hKinds hEM hInfinity
  -- INF-STAGE2-CLASSICAL-ATTRIBUTES-THROUGH-GROUP-TWO
  intro g hg
  exact hSuffice g (hSimple g hg) (hPerfect g hg) (hGood g hg) (hOne g hg) (hInfinite g hg)
    (hImmutable g hg) (hEternal g hg) (hIntellect g hg) (hWill g hg)
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesThroughGroupTwo

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.IdentityWitness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.IdentityWitness
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Analyst composition audit: the same conclusion from the displayed reduced
bundle. The Fourth-Way maximum supplies the witness directly. The frozen
legacy theorem remains unchanged; no premise truth or global minimality follows. -/
theorem uniqueClassicalGodIdentityWithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ := by
  obtain ⟨m, hm, _⟩ := TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
    InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus
  have hNamed :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity.maximeEnsIsGodViaFullDescription
      InAct MoreIn CausesIn esse ComponentOf PriorSimply σ.IsGod hGenus hCauseMore hBeing
      hPerfections hNoComponent hFirstBeing hFull
  have hfGod := hNamed m hm
  -- The attribute interface matches the retained original hMaximal premise.
  -- It is applied at m, with σ.IsGod unchanged throughout.
  have hAttributes :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.ClassicalAttributesIdentity.godHasClassicalAttributes
      σ InPotency InAct GoodIn MoreIn CausesIn esse ComponentOf PriorSimply Composite
      ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill essenceOf esseOf
      hSuffice hMaximal hGenus hCauseMore hUniting hBeing hPreexist hGoodness hPerfections
      hFirstBeing hPrior hNotBoth hKinds hInfinity hEternity hNoComponent hImmaterial hWillFollows
  have hOne : IsTheOneGod σ.IsGod m := by
    intro g hg
    by_cases hSame : g = m
    · exact hSame
    · exact (hm.2 g (hCauseMore g m hSame
        (hGenus esse g (hMaximal g hg) m (fun h => hSame h.symm) hm.1))).elim
  exact ⟨m, hfGod, hOne, hAttributes m hfGod⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.IdentityWitness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.Q11Witness
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.Q11Witness
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Analyst composition audit: the same conclusion from the displayed reduced
bundle. The Fourth-Way maximum supplies the witness directly. The frozen
legacy theorem remains unchanged; no premise truth or global minimality follows. -/
theorem uniqueClassicalGodQ11WithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle) (deity : Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill) :
    UniqueClassicalGodExists σ := by
  obtain ⟨m, hm, _⟩ := TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
    InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus
  have hNamed :=
    TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription
      InAct MoreIn CausesIn esse ComponentOf PriorSimply σ.IsGod hGenus hCauseMore hEM hBeing
      hPerfections hNoComponent hFirstBeing hFull
  have hfMax := hm
  have hfGod := hNamed m hm
  -- This local predicate is the domain of the generic attribute theorems;
  -- it does not redefine σ.IsGod or supply its missing naming converse.
  let Maximal : σ.Being → Prop := IsMaximumIn InAct MoreIn esse
  have hIdentity : GodIsMaximalInBeing Maximal InAct MoreIn esse := fun _ h => h
  have hSimple := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsSimple.godIsSimple
    Maximal Composite InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore m hfMax
  have hPerfect := TruthCore.Results.Case.Catholicism.StageTwo.GodIsPerfect.godIsPerfect
    Maximal InAct MoreIn CausesIn esse hIdentity hGenus hBeing hPreexist hEM m hfMax
  have hGood := TruthCore.Results.Case.Catholicism.StageTwo.GodIsSupremelyGood.godIsSupremelyGood
    Maximal InAct GoodIn MoreIn CausesIn esse hIdentity hGenus hBeing hGoodness hPerfections m hfMax
  have hImmutable := TruthCore.Results.Case.Catholicism.StageTwo.GodIsImmutable.godIsImmutable
    Maximal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth m hfMax
  have hEternal := TruthCore.Results.Case.Catholicism.StageTwo.GodIsEternal.godIsEternal
    Maximal Eternal InPotency InAct MoreIn esse PriorSimply hIdentity hFirstBeing hPrior hNotBoth
    hEternity m hfMax
  have hInfinite := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodIsInfinite.godIsInfinite
    Maximal Composite ComposedOfMatterAndForm Infinite essenceOf esseOf InAct MoreIn CausesIn esse
    hIdentity hUniting hCauseMore hKinds hEM hInfinity m hfMax
  have hIntellect := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasIntellect.godHasIntellect
    Maximal Composite ComposedOfMatterAndForm HasIntellect ComponentOf PriorSimply essenceOf esseOf
    InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent hFirstBeing
    hImmaterial m hfMax
  have hWill := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StageTwo.GodHasWill.godHasWill
    Maximal Composite ComposedOfMatterAndForm HasIntellect HasWill ComponentOf PriorSimply
    essenceOf esseOf InAct MoreIn CausesIn esse hIdentity hUniting hCauseMore hKinds hNoComponent
    hFirstBeing hImmaterial hWillFollows m hfMax
  have hOne := TruthCore.Results.Case.Catholicism.Q11NatureUniqueness.godIsOneFromNature σ.IsGod suppositumOf essenceOf deity
    hIndividual hNature hCommon m hfGod
  -- The checked bridge equivalence groups only attributes of this same witness.
  have hField := classicalAttributesFromNine σ (IsSimple Composite) (IsPerfect InAct)
    (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
    Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill hSuffice m
    ⟨hSimple, hPerfect, hGood, hOne, hInfinite, hImmutable, hEternal, hIntellect, hWill⟩
  exact ⟨m, hfGod, hOne, hField⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.Q11Witness

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.StageOneFull
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.StageOneFull
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Analyst composition audit: the same conclusion from the displayed reduced
bundle. The Fourth-Way maximum supplies the witness directly. The frozen
legacy theorem remains unchanged; no premise truth or global minimality follows. -/
theorem stageOneFullDescriptionWithoutMotion {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (IsGod : Being → Prop)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod)
 :
    GodExists IsGod := by
  obtain ⟨m, hm, _⟩ := TruthCore.Results.Aquinas.SummaTheologiae.QuartaVia.quartaVia
    InAct MoreIn CausesIn bonum verum nobile esse hGrades hApproach hTrue hGenus
  have hNamed := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription
    InAct MoreIn CausesIn esse ComponentOf PriorSimply IsGod hGenus hCauseMore hEM hBeing
    hPerfections hNoComponent hFirstBeing hFull
  exact ⟨m, hNamed m hm⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.StageOneFull

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootFull
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.RootFull
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Analyst composition audit: the same conclusion from the displayed reduced
bundle. The Fourth-Way maximum supplies the witness directly. The frozen
legacy theorem remains unchanged; no premise truth or global minimality follows. -/
theorem catholicismFullDescriptionWithoutMotion (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hGod := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.StageOneFull.stageOneFullDescriptionWithoutMotion
    InAct MoreIn CausesIn bonum verum nobile esse ComponentOf PriorSimply σ.IsGod
    hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ hGod hAttributes
    hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootFull

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootIdentity
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.RootIdentity
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Analyst composition audit: the same conclusion from the displayed reduced
bundle. The Fourth-Way maximum supplies the witness directly. The frozen
legacy theorem remains unchanged; no premise truth or global minimality follows. -/
theorem catholicismIdentityWithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    [DecidableEq σ.Being] [DecidableEq Principle]
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf : σ.Being → Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hWitness := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.IdentityWitness.uniqueClassicalGodIdentityWithoutMotion
    σ InPotency InAct GoodIn MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf hNotBoth
    hGrades hApproach hTrue hGenus hBeing hCauseMore hPerfections hNoComponent hFirstBeing
    hFull hSuffice hMaximal hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows
  obtain ⟨g, hg, hOne, hAttributes⟩ := hWitness
  have hAllAttributes : GodHasClassicalAttributes σ := by
    intro other hOther
    have hSame : other = g := hOne other hOther
    exact hSame.symm ▸ hAttributes
  -- Consume the original skeleton theorem; no church/Creed deduction is restated.
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ ⟨g, hg⟩
    hAllAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootIdentity

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootQ11
open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Results
open TruthCore.Results.Case
open TruthCore.Results.Case.Catholicism
open TruthCore.Results.Case.Catholicism.StrengthConsumers
open TruthCore.Results.Case.Catholicism.StrengthConsumers.RootQ11
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Analyst composition audit: the same conclusion from the displayed reduced
bundle. The Fourth-Way maximum supplies the witness directly. The frozen
legacy theorem remains unchanged; no premise truth or global minimality follows. -/
theorem catholicismQ11WithoutMotion (σ : Signature) {Respect : Type} {Principle : Type}
    (InPotency InAct GoodIn : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop)
    (bonum verum nobile esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (essenceOf esseOf suppositumOf : σ.Being → Principle) (deity : Principle)
    (hNotBoth : NotActAndPotencyInSameRespectReading InAct InPotency)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect InAct)
      (IsSupremelyGood InAct GoodIn CausesIn esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill)
    (hIndividual : IndividuatingBasisIsIncommunicableReading suppositumOf)
    (hNature : GodSuppositumIsNatureReading σ.IsGod suppositumOf essenceOf)
    (hCommon : ProperGodInstancesHaveCommonNatureReading σ.IsGod essenceOf deity)
    (hUniting : CompositeHasAUnitingCauseReading Composite CausesIn esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading InAct CausesIn esse)
    (hGoodness : GoodnessIsActualityReading GoodIn InAct)
    (hPrior : ActSimplyPriorToPotencyReading InAct InPotency PriorSimply)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading ComposedOfMatterAndForm Composite
      essenceOf esseOf)
    (hInfinity : SubsistentBeingIsInfiniteReading essenceOf esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hImmaterial : ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)
    (hWillFollows : WillFollowsIntellectReading HasIntellect HasWill)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ := by
  have hWitness := TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.Q11Witness.uniqueClassicalGodQ11WithoutMotion
    σ InPotency InAct GoodIn MoreIn CausesIn bonum verum nobile esse
    ComponentOf PriorSimply Composite ComposedOfMatterAndForm Infinite Eternal HasIntellect HasWill
    essenceOf esseOf suppositumOf deity hNotBoth
    hGrades hApproach hTrue hGenus hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing
    hFull hSuffice hIndividual hNature hCommon hUniting hPreexist hGoodness hPrior hKinds hInfinity hEternity
    hImmaterial hWillFollows
  obtain ⟨g, hg, hOne, hAttributes⟩ := hWitness
  have hAllAttributes : GodHasClassicalAttributes σ := by
    intro other hOther
    have hSame : other = g := hOne other hOther
    exact hSame.symm ▸ hAttributes
  -- Consume the original skeleton theorem; no church/Creed deduction is restated.
  exact TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ ⟨g, hg⟩
    hAllAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Case.Catholicism.StrengthConsumers.RootQ11

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessarilyUnderived
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage
open TruthCore.Causality.GradedSupportFoundation
open TruthCore.Causality.GradedSupportFoundation.Control
open TruthCore.Causality.Round2Grounding (ActualGroundIsMoreInEsse)
open TruthCore.Causality.Round3FourthWay (NoInfiniteAscentInBeing)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.GradedSupportFoundation
/-- Re-routed sibling (#1517): the hypothesis `hCause` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Ascent of support at every world from the Aristotelian cause principle and
the every-world ground-cause bridge. -/
theorem everywhereAscentOfCause {W B R : Type} (m : Profile W B)
    (CausesIn : B → B → R → Prop) (MoreIn : R → B → B → Prop) (esse : R)
    (hCause : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hBridge : SupportIsDistinctEsseCauseEverywhere m CausesIn esse) :
    SupportAscendsInEsseEverywhere m MoreIn esse := by
  intro v a b ha hb hv hg
  obtain ⟨hne, hc⟩ := hBridge v a b ha hb hv hg
  exact hCause a b hne hc
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.NecessarilyUnderived
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage
open TruthCore.Causality.GradedSupportFoundation
open TruthCore.Causality.GradedSupportFoundation.Control
open TruthCore.Causality.Round2Grounding (ActualGroundIsMoreInEsse)
open TruthCore.Causality.Round3FourthWay (NoInfiniteAscentInBeing)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.GradedSupportFoundation
/-- Re-routed sibling (#1517): the hypothesis `hCause` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: The ascent premise from the Aristotelian cause principle: a distinct cause
of a quality in another is more such than it; an actual concrete ground of an
actual concretum is a distinct cause of its being. -/
theorem groundMoreInEsseOfCause {W B R : Type} (m : Profile W B) (w : W)
    (CausesIn : B → B → R → Prop) (MoreIn : R → B → B → Prop) (esse : R)
    (hCause : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hBridge : ActualGroundIsDistinctEsseCause m w CausesIn esse) :
    ActualGroundIsMoreInEsse m w MoreIn esse := by
  intro a b ha hb hg
  obtain ⟨hne, hc⟩ := hBridge a b ha hb hg
  exact hCause a b hne hc
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.GradedSupportFoundation

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.PriorityInBeing
open TruthCore.Causality.PriorityInBeing
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Case.Catholicism (FirstUnmovedMoverIsPureAct MaximeEnsIsGod)
open TruthCore.Causality.Round2PerfectionPrimacy
open TruthCore.Causality.Round5Worklist (DependenceForBeingIsCausedBeing)
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.PriorityInBeing
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Every first mover moved by none is first in being: the PRIOR_4 sibling of
argument f8992ef7, by the existing theorem `firstMoverIsFirstBeing` applied to
the relation `PriorInBeing CanBeWithout`. -/
theorem firstMoverIsFirstInBeing {Being : Type} {Respect : Type}
    (MovedIn : Being → Respect → Prop)
    (MovesIn : Being → Being → Respect → Prop)
    (InAct : Being → Respect → Prop)
    (CanBeWithout : Being → Being → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop)
    (bonum verum nobile esse : Respect) (God : Being → Prop)
    (hGrades : GradesFoundInThingsReading MoreIn bonum verum nobile)
    (hApproach : GradesByApproachToAMaximumReading InAct MoreIn)
    (hTrue : MostTrueIsMostBeingReading InAct MoreIn verum esse)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hInAct : MovesOnlyAsInActReading MovesIn InAct)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hGod : MaximeEnsIsGod InAct MoreIn esse God)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hPriorCause : PriorInBeingIsCauseOfBeing CanBeWithout CausesIn esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle) :
    FirstUnmovedMoverIsFirstInBeing MovedIn MovesIn CanBeWithout :=
  TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Aquinas.SummaTheologiae.FirstMoverIsFirstBeing.firstMoverIsFirstBeing
    MovedIn MovesIn InAct (PriorInBeing CanBeWithout) MoreIn CausesIn bonum verum nobile
    esse God hGrades hApproach hTrue hGenus hInAct hBeing hGod hApplied hPriorCause
    hCauseMore hEM
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.PriorityInBeing

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.TermSenseForks4
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.TermSenseForks
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.TermSenseForks4
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Stage 1 from the quarta via's own conclusion: some MAXIMAL being causes
being in every other being (STMT-MAXIME-ENS-CAUSES-BEING-OF-ALL). That witness
is the only maximal being (a second one would have being caused by the first,
so be exceeded by it), causes every perfection of every other being, and is
remote from all; so, by the fuller naming premise, God exists. The quarta via's
grades, approach, truth-to-being and genus premises are replaced by its
conclusion. -/
theorem godExistsFromMaximeEnsCausingAll {Being Respect : Type}
    (InAct : Being → Respect → Prop) (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (IsGod : Being → Prop)
    (hMaxime : MaximeEnsCausesBeingOfAllReading InAct MoreIn CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod) :
    GodExists IsGod := by
  obtain ⟨m, hMax, hCauses⟩ := hMaxime
  have hUnique : ∀ m', IsMaximumIn InAct MoreIn esse m' → m' = m := by
    intro m' hMax'
    rcases hEM (m' = m) with h | hne
    · exact h
    · exact absurd (hCauseMore m m' (fun h => hne h.symm) (hCauses m' hne hMax'.1))
        (hMax'.2 m)
  have hEvery : CausesEveryPerfectionOfOthers InAct CausesIn m :=
    fun x r hOther hAct => hPerfections m x r (hCauses x hOther (hBeing x r hAct)) hAct
  have hRemote : RemoteFromAll ComponentOf m :=
    fun x hComponent => hNoComponent m x hComponent (hFirstBeing m hMax)
  exact ⟨m, hFull m hMax hCauses hEvery hRemote hUnique⟩
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.TermSenseForks4

namespace TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.TermSenseForks4
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.TermSenseForks
open TruthCore.Results
open TruthCore.Results.Causality
open TruthCore.Results.Causality.TermSenseForks4
/-- Re-routed sibling (#1517): the hypothesis `hCauseMore` is the esse instance `CauseOfBeingIsMoreInBeing` (cffad050), not the unrestricted 'more such' d5a94eb1; the proof is the original one with that respect argument dropped. Original docstring: Catholicism (phase 1) from the quarta via's own conclusion: the root route
CATHOLICISM-FROM-FULL-DESCRIPTION-WITHOUT-MOTION with its four quarta via
premises (grades found in things, grades by approach to a maximum, most true is
most being, the maximum in a genus causes all in it) replaced by their
conclusion STMT-MAXIME-ENS-CAUSES-BEING-OF-ALL. -/
theorem catholicismFromMaximeEnsCausingAll (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hMaxime : MaximeEnsCausesBeingOfAllReading InAct MoreIn CausesIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hCauseMore : TruthCore.Case.Catholicism.PreexistenceWithoutTransfer.CauseOfBeingIsMoreInBeing CausesIn MoreIn esse)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hAttributes : GodHasClassicalAttributes σ)
    (hRevelation : RevelationPossibleAndRecognizable σ)
    (hJesus : JesusClaimedDivineAuthorityAndRose σ)
    (hFounded : ChristFoundedVisibleChurch σ)
    (hCatholic : ChristsChurchIsCatholicChurch σ)
    (hDivineFounding : BridgeChristsChurchFoundedByGod σ)
    (hOnlyTruth : BridgeGodFoundedAuthorityProposesOnlyTruth σ)
    (hProposes : CatholicChurchDefinitivelyProposesCreed σ) :
    CatholicismTrue σ :=
  TruthCore.Results.Case.Catholicism.Skeleton.catholicismSkeleton σ
    (TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.TermSenseForks4.godExistsFromMaximeEnsCausingAll InAct MoreIn CausesIn esse ComponentOf PriorSimply σ.IsGod
      hMaxime hBeing hCauseMore hEM hPerfections hNoComponent hFirstBeing hFull)
    hAttributes hRevelation hJesus hFounded hCatholic hDivineFounding hOnlyTruth hProposes
end TruthCore.Results.Case.Catholicism.MoreInBeingReroute.Causality.TermSenseForks4

