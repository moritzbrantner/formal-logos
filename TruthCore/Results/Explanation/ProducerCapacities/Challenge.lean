import TruthCore.Explanation.ProducerCapacities

namespace TruthCore.Results.Explanation.ProducerCapacities

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.RootWithoutLimitingPrinciple
open TruthCore.Explanation.ProducerCapacities
open TruthCore.Latin.Aquinas.SummaTheologiae

theorem structural {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (PriorSimply : B → B → Prop) (Composite MatterForm : B → Prop)
    (hRoot : NecessaryActualRootAt m w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply) :
    NecessaryRootWithoutLimitingPrincipleAt m w p Composite PriorSimply := by
  sorry

theorem capacities : CapacityTest := by
  sorry

end TruthCore.Results.Explanation.ProducerCapacities
