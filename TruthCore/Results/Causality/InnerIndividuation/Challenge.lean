import TruthCore.Causality.InnerIndividuation
import TruthCore.Results.Causality.IntentionalUnity.Solution
import TruthCore.Results.Causality.PowerIndividuation.Solution

namespace TruthCore.Results.Causality.InnerIndividuation

open TruthCore.Causality.InnerIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.RootIndividuation (Basis Matches Separates)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Latin.Aquinas.SummaTheologiae (IndividuatingBasisIsIncommunicableReading)

theorem necessary {W B T R O E A P C D : Type} (m : Profile W B) (w : W)
    (K : CausalityFrame W B T R) (occurs : W → O → Prop) (bearer : O → B)
    (exercise : O → E) (concerns : O → C → Prop) (real : B → A → Prop) (realize : O → A)
    (basis nature : B → P) (full : P → D ⊕ (C × C) → Prop)
    (start : ActualRootExistsAt m w)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : Basis m w basis nature)
    (matchOne : Matches m w nature (singles full))
    (identify : Separates m w nature full)
    (record : RecordsPairs m w K occurs bearer exercise concerns nature full)
    (shared : SharedExercise m w K occurs bearer exercise concerns)
    (simple : SimpleRoots m w real)
    (intrinsic : IntrinsicAtRoots m w K occurs bearer exercise real realize)
    (complete : OperationProfileComplete bearer exercise realize) :
    NecessaryActualRootAt m w := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.InnerIndividuation
