import TruthCore.Explanation.ValueSelection.Maxima
import TruthCore.Results.Explanation.ValueSelection.Solution
import TruthCore.Logic.CogitoConcrete
import TruthCore.Ontology.ConcreteAbstract

namespace TruthCore.Results.Explanation.ValueSelection.Maxima
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection
open TruthCore.Explanation.ValueSelection.Maxima
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Ontology.ConcreteAbstract (HasEsseInRe)

theorem sharedMemberOfEqualLowerSets {W B X R : Type} (V : ValueAccount W B X)
    (InAct : B → R → Prop) (esse : R) (w : W)
    (hL : EqualLowerSets V) (hP : PermissiveLaw V) (hX : ExclusiveRealization V)
    (hI : InvariantRealization V) (hT : ExistenceThroughRealization V)
    (hB : InhabitedConcreteAt V.ontic (HasEsseInRe InAct esse) w) :
    SharedMember V (HasEsseInRe InAct esse) := by
  sorry

open TruthCore.Explanation.ValueSelection.Example
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)

theorem maximaCertificate : MaximaCertificate := by
  sorry

end TruthCore.Results.Explanation.ValueSelection.Maxima
