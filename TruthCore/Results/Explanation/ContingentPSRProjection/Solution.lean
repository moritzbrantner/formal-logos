module

public import TruthCore.Explanation.ContingentPSRProjection
public import TruthCore.Results.Explanation.ContingentExistenceScope.Solution
public import TruthCore.Results.Explanation.PSRStrength.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ContingentPSRProjection

open TruthCore.Explanation.BruteContingencyParity (NoBruteContingentExistenceAt)
open TruthCore.Explanation.ContingentPSRProjection
open TruthCore.Explanation.ExistencePSR (ExistenceFact Reason)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)

/-- Apply the propositional PSR to the existence fact, then use the explicit
coverage bridge at the same actual world and for the same being. -/
theorem localExistenceOfContingentFacts {W B F : Type} (A : Arena W B F)
    (tokens : W → Reason B → ExistenceFact B → Prop) (w : W)
    (hPSR : ContingentPSR A w) (hProjection : ExistenceProjectionAt A tokens w) :
    NoBruteContingentExistenceAt ⟨A.ontic, tokens⟩ w :=
  TruthCore.Results.Explanation.ContingentExistenceScope.localExistenceOfContingentExistence
    A tokens w
    (TruthCore.Results.Explanation.ContingentExistenceScope.contingentExistenceOfContingentPSR
      A w hPSR)
    hProjection

/-- Same `ground false` arena on both sides. The reason-token assignment is the
only change; no claim about metaphysical bruteness follows. -/
theorem tokenTransferControl : TokenTransferControl := by
  obtain ⟨_, hCoherent, hPSR, _⟩ :=
    TruthCore.Results.Explanation.PSRStrength.strengthMap.2.2.2.1
  have hChoice : ContingentAt (ground false).ontic false .choice := by
    exact ⟨rfl, true, True.intro, Bool.noConfusion⟩
  have hExplained : Explained (ground false) false .choice :=
    ⟨.ground, rfl⟩
  have hProjection : ExistenceProjectionAt (ground false) groundTokens false := by
    refine ⟨⟨fun x => (hCoherent false x).mpr, fun x v _ => (hCoherent v x).mp⟩, ?_⟩
    intro x hx _
    cases x with
    | ground =>
      obtain ⟨_, _, _, hAbsent⟩ := hx
      exact (hAbsent True.intro).elim
    | choice => exact ⟨.circumstance .ground, rfl, rfl, rfl⟩
  refine ⟨hPSR, hCoherent, hChoice, ?_, ?_, hProjection,
    localExistenceOfContingentFacts (ground false) groundTokens false (hPSR false) hProjection⟩
  · intro hTransfer
    obtain ⟨_, hToken⟩ := hTransfer .choice hChoice hExplained
    exact hToken
  · intro hExistencePSR
    obtain ⟨_, hToken⟩ := hExistencePSR .choice hChoice
    exact hToken

end TruthCore.Results.Explanation.ContingentPSRProjection
