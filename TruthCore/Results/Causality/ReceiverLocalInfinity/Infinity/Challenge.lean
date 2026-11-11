import TruthCore.Causality.ReceiverLocalInfinity
namespace TruthCore.Results.Causality.ReceiverLocalInfinity.Infinity
open TruthCore.Causality.EsseReceptionDefinitionFork
open TruthCore.Causality.ReceiverLocalInfinity
open TruthCore.Latin.Aquinas.DeEnte
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.InfinityReception
 theorem infinity (f : Frame) (Infinite EsseLimited : f.Being → Prop)
    (R : f.Principle → f.Principle → Prop)
    (hOnly : EsseLimitedOnlyThroughReceptionReading EsseLimited (f.Received f.selected))
    (hNature : IdentityScopedOwnEssence f)
    (hPotency : ReceiverInPotencyToReceivedEsseReading f.esseOf (f.Received f.selected) R)
    (hLocal : NoSelfPotencyAtIdentityReceivers f R)
    (hInfinite : UnlimitedEsseIsInfiniteReading EsseLimited Infinite) :
    SubsistentBeingIsInfiniteReading f.essenceOf f.esseOf Infinite := by
  sorry
end TruthCore.Results.Causality.ReceiverLocalInfinity.Infinity
