module

public import TruthCore.Causality.ReceiverLocalInfinity
@[expose] public section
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
  intro x hx
  apply hInfinite x
  intro hl
  obtain ⟨r, hr⟩ := hOnly x hl
  have he : r = f.esseOf x := (hNature x r hx hr).trans hx.symm
  exact hLocal x r hx hr (he ▸ hPotency x r hr)
end TruthCore.Results.Causality.ReceiverLocalInfinity.Infinity
