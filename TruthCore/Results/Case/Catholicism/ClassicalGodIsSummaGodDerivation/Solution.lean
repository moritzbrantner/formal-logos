module

public import TruthCore.Results.Case.Catholicism.SummaGodFullNaming.Solution
public import TruthCore.Causality.GodMaximalCausal

/-!
# Deriving the GOD_4 → GOD_2 identification (#2239 follow-up)

`ClassicalGodIsSummaGod` (3273cc64): whatever is the God of classical theism
(`Signature.IsGod`, GOD_4) is what the *Summa* calls God (the free `God`, GOD_2).
GOD_2 is a primitive parameter whose content comes only from the premises that
use it, so no derivation of the identification can avoid a premise that gives a
sufficient condition for GOD_2 (a naming premise here; the smaller
`GodSenseBridgesFromMaximeEns.classicalGodIsSummaGodFromMaximeEns` uses
`MaximeEnsIsGod`). Given a naming premise, the identification follows from what the root route already
says of `IsGod`: a classical God is maximal in being (`GodIsMaximalInBeing`,
4c79298d), causes the being of every other being (`GodCausesBeingOfAllOthers`,
86d02b69), and there is at most one maximum in being (`AtMostOneMaximeEns`,
5a594b1e). So a classical God meets the naming description and is named.

* `classicalGodIsSummaGodFromReducedNaming` uses the reduced GOD_2 naming
  premise (e39a4fce).
* `classicalGodIsSummaGodFromSummaFullNaming` uses the weaker fuller GOD_2
  naming premise (`SummaGodNamesTheFullyDescribedPrinciple`), at the price of
  the two bridges that supply the fuller description's extra conditions
  (`CauseOfBeingCausesEveryPerfection`, and remoteness from
  `NoComponentIsFirstBeingReading` with `MaximumInBeingIsFirstBeing`).

Neither result makes a route to a GOD_2 naming conclusion non-circular: each
needs a sufficient condition for GOD_2, which already yields the GOD_2
conclusions.
-/

@[expose] public section

namespace TruthCore.Results.Case.Catholicism.ClassicalGodIsSummaGodDerivation

open TruthCore.Case.Catholicism
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Causality.GodMaximalCausal (GodCausesBeingOfAllOthers)

/-- GOD_4 → GOD_2 from the reduced GOD_2 naming premise and three root-route
statements about `IsGod` and maxima. -/
theorem classicalGodIsSummaGodFromReducedNaming (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect) (God : σ.Being → Prop)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hCauses : GodCausesBeingOfAllOthers σ.IsGod CausesIn esse)
    (hOne : AtMostOneMaximeEns InAct MoreIn esse)
    (hName : GodNamesTheUniqueMaximeEns InAct MoreIn CausesIn esse God) :
    ClassicalGodIsSummaGod σ God :=
  fun g hg => hName g (hMaximal g hg) (fun x hx _ => hCauses g x hg hx)
    (fun m' hm' => hOne m' g hm' (hMaximal g hg))

/-- GOD_4 → GOD_2 from the fuller GOD_2 naming premise, the same three
statements, and the bridges that give every perfection and remoteness. -/
theorem classicalGodIsSummaGodFromSummaFullNaming (σ : Signature) {Respect : Type}
    (InAct : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (ComponentOf PriorSimply : σ.Being → σ.Being → Prop) (God : σ.Being → Prop)
    (hMaximal : GodIsMaximalInBeing σ.IsGod InAct MoreIn esse)
    (hCauses : GodCausesBeingOfAllOthers σ.IsGod CausesIn esse)
    (hOne : AtMostOneMaximeEns InAct MoreIn esse)
    (hPerfections : CauseOfBeingCausesEveryPerfection InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFirstBeing : MaximumInBeingIsFirstBeing InAct MoreIn esse PriorSimply)
    (hName : SummaGodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf God) :
    ClassicalGodIsSummaGod σ God :=
  fun g hg => hName g (hMaximal g hg) (fun x hx _ => hCauses g x hg hx)
    (fun x r hx hAct => hPerfections g x r (hCauses g x hg hx) hAct)
    (fun x hComponent => hNoComponent g x hComponent (hFirstBeing g (hMaximal g hg)))
    (fun m' hm' => hOne m' g hm' (hMaximal g hg))

end TruthCore.Results.Case.Catholicism.ClassicalGodIsSummaGodDerivation
