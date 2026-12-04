module

public import TruthCore.Case.Catholicism.ClassicalGodIsSummaGod
public import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.Solution
public import TruthCore.Results.Aquinas.SummaTheologiae.ReducedDescriptionSuffices.Solution

/-!
# The maxime ens routes with the GOD_4 → GOD_2 passage explicit (#2239, #2352)

The fuller naming premise `GodNamesTheFullyDescribedPrinciple`
(STMT-GOD-NAMES-THE-FULLY-DESCRIBED-PRINCIPLE, 1ec205ed) is read and filled at
the signature's `IsGod` (GOD_4) on every root route. Five frozen results
(3e86eea5, 7be49bc0, 1ac60473, e28fb989, 2dc44ef4) instead apply it at the
free `God` parameter of their conclusion, the Summa's God (GOD_2:
STMT-MAXIME-ENS-IS-GOD, STMT-GOD-NAMES-THE-UNIQUE-MAXIME-ENS). Read as their
records read them (premise at GOD_4, conclusion at GOD_2) they pass between the
two predicates with no premise relating them.

Each theorem here takes the naming premise at `σ.IsGod`, as the root does, and
the open identification `ClassicalGodIsSummaGod` (3273cc64, GOD_4 → GOD_2) as
an explicit premise, derives the naming premise at the Summa's God
(`fullNamingAtSummaGod`), and then applies the frozen result. The derivation is
the frozen result's; these are thin compositions that make the passage a stated,
separately assessable premise. `classicalGodIsSummaGod_can_fail` shows that the
identification is not a logical truth; it is derived conditionally elsewhere
(`ClassicalGodIsSummaGodDerivation`, `GodSenseBridgesFromMaximeEns`). With `God` taken as `σ.IsGod` the
identification holds trivially and each theorem says what the frozen result says
at `IsGod`, so the gain is an explicit premise, not extra warrant.
-/

@[expose] public section

namespace TruthCore.Results.Case.Catholicism.MaximeEnsSummaGod

open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- The naming premise is monotone in the named predicate: read at `σ.IsGod`
(GOD_4), together with the identification GOD_4 → GOD_2, it holds at the Summa's
`God` (GOD_2). -/
theorem fullNamingAtSummaGod (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God :=
  fun m hMax hCause hPerf hRemote hUnique => hIdentify m (hFull m hMax hCause hPerf hRemote hUnique)

/-- Thin composition of `MaximeEnsIsGodViaFullDescription` (3e86eea5) with the
naming premise at `σ.IsGod` and the identification GOD_4 → GOD_2. -/
theorem maximeEnsIsGodViaFullDescription (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    MaximeEnsIsGod InAct MoreIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hGenus hCauseMore hEM hBeing
    hPerfections hNoComponent hFirstBeing
    (fullNamingAtSummaGod σ InAct MoreIn CausesIn esse ComponentOf God hFull hIdentify)

/-- Thin composition of `MaximeEnsIsGodViaFullDescriptionIdentity` (7be49bc0,
decidable identity of beings in place of excluded middle) with the naming
premise at `σ.IsGod` and the identification GOD_4 → GOD_2. -/
theorem maximeEnsIsGodViaFullDescriptionIdentity (σ : Signature) {Respect : Type}
    [DecidableEq σ.Being]
    (InAct : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    MaximeEnsIsGod InAct MoreIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescriptionIdentity.maximeEnsIsGodViaFullDescription
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hGenus hCauseMore hBeing
    hPerfections hNoComponent hFirstBeing
    (fullNamingAtSummaGod σ InAct MoreIn CausesIn esse ComponentOf God hFull hIdentify)

/-- Thin composition of `CausalPerfectionTransfer.naming` (1ac60473) with the
naming premise at `σ.IsGod` and the identification GOD_4 → GOD_2. -/
theorem causalPerfectionTransferNaming (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    MaximeEnsIsGod InAct MoreIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.naming
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hGenus hCauseMore hEM hBeing
    hTransfer hNoComponent hFirstBeing
    (fullNamingAtSummaGod σ InAct MoreIn CausesIn esse ComponentOf God hFull hIdentify)

/-- Thin composition of `CausalPerfectionTransfer.reducedDescription` (e28fb989)
with the naming premise at `σ.IsGod` and the identification GOD_4 → GOD_2. -/
theorem causalPerfectionTransferReducedDescription (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.reducedDescription
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hBeing hTransfer hNoComponent
    hFirstBeing (fullNamingAtSummaGod σ InAct MoreIn CausesIn esse ComponentOf God hFull hIdentify)

/-- Thin composition of `ReducedDescriptionSuffices` (2dc44ef4, version (b) of
the reduced naming premise's discharge) with the naming premise at `σ.IsGod`
and the identification GOD_4 → GOD_2. -/
theorem reducedDescriptionSuffices (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop)
    (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God :=
  TruthCore.Results.Aquinas.SummaTheologiae.ReducedDescriptionSuffices.reducedDescriptionSuffices
    InAct MoreIn CausesIn esse ComponentOf PriorSimply God hBeing hPerfections hNoComponent
    hFirstBeing (fullNamingAtSummaGod σ InAct MoreIn CausesIn esse ComponentOf God hFull hIdentify)

end TruthCore.Results.Case.Catholicism.MaximeEnsSummaGod
