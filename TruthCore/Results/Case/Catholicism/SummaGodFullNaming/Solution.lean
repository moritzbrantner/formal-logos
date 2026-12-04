module

public import TruthCore.Results.Case.Catholicism.MaximeEnsSummaGod.Solution
public import TruthCore.Results.Causality.NamingVeracityBatch1.Solution

/-!
# The fuller naming premise read at the Summa's God (#2239 option b)

`SummaGodNamesTheFullyDescribedPrinciple` is the GOD_2 reading of the fuller
naming premise: the fully described principle is the one the *Summa* calls God.
It is the hypothesis the five frozen maxime ens results (3e86eea5, 7be49bc0,
1ac60473, e28fb989, 2dc44ef4) actually take at their free `God`. Two results
place it:

* `summaNamingFromClassical`: the root's naming premise at `IsGod` (GOD_4) and
  the open identification `ClassicalGodIsSummaGod` (GOD_4 → GOD_2) entail it.
* `summaNamingFromReduced`: the reduced naming premise at the same `God`
  entails it (the fuller description only adds antecedents). This is the strength
  order that relation f2ac92e7 stated across senses; here both sides are GOD_2.

The five route theorems take it as their naming premise, as an open weaker
alternative to the pair (naming at `IsGod`, identification). Their derivations
are the frozen results'.
-/

@[expose] public section

namespace TruthCore.Results.Case.Catholicism.SummaGodFullNaming

open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- The root's naming premise at `σ.IsGod` and the identification GOD_4 → GOD_2
give the naming premise at the Summa's God. -/
theorem summaNamingFromClassical (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God :=
  TruthCore.Results.Case.Catholicism.MaximeEnsSummaGod.fullNamingAtSummaGod σ InAct MoreIn
    CausesIn esse ComponentOf God hFull hIdentify

/-- Strength order within GOD_2: the reduced naming premise entails the fuller
one at the same `God`. -/
theorem summaNamingFromReduced {Being Respect : Type} (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop) (CausesIn : Being → Being → Respect → Prop)
    (esse : Respect) (ComponentOf : Being → Being → Prop) (God : Being → Prop)
    (hReduced : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God) :
    SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God :=
  TruthCore.Results.Causality.NamingVeracityBatch1.reducedNamingEntailsFull InAct MoreIn
    CausesIn esse ComponentOf God hReduced

/-- `MaximeEnsIsGodViaFullDescription` (3e86eea5) with its naming premise read at
the Summa's God. -/
theorem maximeEnsIsGodViaFullDescription {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hSumma : SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    MaximeEnsIsGod InAct MoreIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hGenus hCauseMore hEM hBeing
    hPerfections hNoComponent hFirstBeing hSumma

/-- `MaximeEnsIsGodViaFullDescriptionIdentity` (7be49bc0) with its naming premise
read at the Summa's God. -/
theorem maximeEnsIsGodViaFullDescriptionIdentity {Being : Type} {Respect : Type}
    [DecidableEq Being]
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hSumma : SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    MaximeEnsIsGod InAct MoreIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity.maximeEnsIsGodViaFullDescription
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hGenus hCauseMore hBeing
    hPerfections hNoComponent hFirstBeing hSumma

/-- `CausalPerfectionTransfer.naming` (1ac60473) with its naming premise read at
the Summa's God. -/
theorem causalPerfectionTransferNaming {Being Respect : Type}
    (InAct : Being → Respect → Prop) (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hSumma : SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    MaximeEnsIsGod InAct MoreIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.naming
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hGenus hCauseMore hEM hBeing
    hTransfer hNoComponent hFirstBeing hSumma

/-- `CausalPerfectionTransfer.reducedDescription` (e28fb989) with its naming
premise read at the Summa's God. -/
theorem causalPerfectionTransferReducedDescription {Being Respect : Type}
    (InAct : Being → Respect → Prop) (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hSumma : SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.reducedDescription
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hBeing hTransfer hNoComponent
    hFirstBeing hSumma

/-- `ReducedDescriptionSuffices` (2dc44ef4) with its naming premise read at the
Summa's God. -/
theorem reducedDescriptionSuffices {Being : Type} {Respect : Type}
    (InAct : Being → Respect → Prop)
    (MoreIn : Respect → Being → Being → Prop)
    (CausesIn : Being → Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : Being → Being → Prop) (God : Being → Prop)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hSumma : SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.ReducedDescriptionSuffices.reducedDescriptionSuffices
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hBeing hPerfections hNoComponent
    hFirstBeing hSumma

end TruthCore.Results.Case.Catholicism.SummaGodFullNaming
