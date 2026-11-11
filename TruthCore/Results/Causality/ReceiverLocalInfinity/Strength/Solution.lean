module

public import TruthCore.Causality.ReceiverLocalInfinity
@[expose] public section
namespace TruthCore.Results.Causality.ReceiverLocalInfinity.Strength
open TruthCore.Causality.EsseReception
open TruthCore.Causality.EsseReceptionDefinitionFork
open TruthCore.Causality.ReceiverLocalInfinity
 theorem strength (f : Frame) (R : f.Principle → f.Principle → Prop)
    (h : NothingInReceptivePotencyToItself R) :
    NoSelfPotencyAtIdentityReceivers f R := by
  intro x r _ _
  exact h r
end TruthCore.Results.Causality.ReceiverLocalInfinity.Strength
