import TruthCore.Case.Catholicism.ClassicalGodIsSummaGod
import TruthCore.Case.Catholicism.FirstSourceIdentification
import TruthCore.Results.Aquinas.SummaTheologiae.MaximeEnsIsGodViaFullDescription.Solution

/-!
# The GOD_2 ↔ GOD_4 bridges from maxime ens statements (#2239 follow-up)

Two derivations that use no naming premise of GOD_2 beyond a sufficient
condition for it, and none that supplies a bearer.

* `classicalGodIsSummaGodFromMaximeEns`: GOD_4 → GOD_2 (3273cc64) from
  `MaximeEnsIsGod` at the Summa's God (957a71fe, every maximum in being is GOD_2)
  and `GodIsMaximalInBeing` (4c79298d). A smaller sufficient set than the
  naming-premise derivations in `ClassicalGodIsSummaGodDerivation`.
* `summaGodIsClassicalGodFromMaximum`: GOD_2 → GOD_4 (e165f4aa) from
  `SummaGodIsMaximum` (f790dfca, every GOD_2 bearer is maximal in being) and
  `MaximeEnsIsClassicalGod` (every maximum in being is GOD_4). Unlike
  `FirstSourceIdentification.summaFromCommonMaximum` (31e93031) it needs no
  `GodExists`.
* `maximeEnsIsClassicalGodViaFullDescription`: `MaximeEnsIsClassicalGod` from the
  root's naming premise `GodNamesTheFullyDescribedPrinciple` at `σ.IsGod`
  (1ec205ed) and the stage-1 maxime ens bridges, by the frozen result
  `MaximeEnsIsGodViaFullDescription.maximeEnsIsGodViaFullDescription` at `σ.IsGod`.
-/

namespace TruthCore.Results.Case.Catholicism.GodSenseBridgesFromMaximeEns

open TruthCore.Case.Catholicism
open TruthCore.Case.Catholicism.FirstSourceIdentification
open TruthCore.Causality.TermSenseForks (SummaGodIsClassicalGod)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)

/-- GOD_4 → GOD_2 from "every maximum in being is GOD_2" and "every GOD_4
bearer is maximal in being". -/
theorem classicalGodIsSummaGodFromMaximeEns (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (esse : Respect) (God : σ.Being → Prop)
    (hMaxIsGod : MaximeEnsIsGod InAct MoreIn esse God)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse) :
    ClassicalGodIsSummaGod σ God := by
  sorry

/-- GOD_2 → GOD_4 from "every GOD_2 bearer is maximal in being" and "every
maximum in being is GOD_4". No existence premise. -/
theorem summaGodIsClassicalGodFromMaximum (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (esse : Respect) (God : σ.Being → Prop)
    (hNames : SummaGodIsMaximum God InAct MoreIn esse)
    (hMaxIsClassical : MaximeEnsIsClassicalGod σ InAct MoreIn esse) :
    SummaGodIsClassicalGod σ God := by
  sorry

/-- Every maximum in being is GOD_4, from the root's naming premise at `σ.IsGod`
and the stage-1 bridges, by the frozen full-description result. -/
theorem maximeEnsIsClassicalGodViaFullDescription (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hCauseMore : CauseOfQualityInAnotherIsMoreSuchReading CausesIn MoreIn)
    (hEM : TruthCore.Logic.ExcludedMiddle)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod) :
    MaximeEnsIsClassicalGod σ InAct MoreIn esse := by
  sorry

end TruthCore.Results.Case.Catholicism.GodSenseBridgesFromMaximeEns
