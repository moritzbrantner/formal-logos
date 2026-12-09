module

public import TruthCore.Explanation.ContingentExistenceScope

@[expose] public section

namespace TruthCore.Results.Explanation.ContingentExistenceScope

open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.PSRSelfApplication
open TruthCore.Explanation.ContingentExistenceScope
open TruthCore.Explanation.ContingentPSRProjection
open TruthCore.Explanation.BruteContingencyParity (NoBruteContingentExistenceAt)
open TruthCore.Explanation.ExistencePSR (ExistenceFact Reason)
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)

/-- Pure scope restriction. This instantiates the universal premise; it is not
an independent argument for the narrowed PSR. -/
theorem contingentExistenceOfContingentPSR {W B F : Type} (A : Arena W B F)
    (w : W) (hPSR : ContingentPSR A w) : ContingentExistencePSR A w :=
  fun f _ hf => hPSR f hf

/-- A second sufficient package: all actual existence facts have reasons, and
the designated existence facts faithfully represent the same bearers. Neither
premise is established by this conditional application. -/
theorem contingentExistenceOfExistencePSR {W B F : Type} (A : Arena W B F)
    (w : W) (hPSR : ExistencePSR A w) (hCoherent : Coherent A) :
    ContingentExistencePSR A w := by
  intro f ⟨x, hx⟩ hf
  cases hx
  exact hPSR x ((hCoherent w x).mp hf.1)

/-- The #2389 projection needs coverage only for the designated existence
facts. Its truth and token bridges keep exactly the same world and bearer. -/
theorem localExistenceOfContingentExistence {W B F : Type} (A : Arena W B F)
    (tokens : W → Reason B → ExistenceFact B → Prop) (w : W)
    (hPSR : ContingentExistencePSR A w)
    (hProjection : ExistenceProjectionAt A tokens w) :
    NoBruteContingentExistenceAt ⟨A.ontic, tokens⟩ w := by
  intro x hx
  have hFact : Contingent A w (A.exist x) :=
    failure_transport (Access A) w (fun v => A.holds v (A.exist x))
      (fun v => A.ontic.ExistsAt v x) (hProjection.1.2 x)
      (hProjection.1.1 x hx.1) hx.2
  exact hProjection.2 x hx (hPSR (A.exist x) ⟨x, rfl⟩ hFact)

/-- A coherent, factive and contingently irreflexive interpretation in which an
actual contingent bearer's existence is explained but an independent contingent
event is not. Both directions of the different modal extensions are exposed. -/
theorem strictScopeControl : StrictScopeControl := by
  have hCoherent : Coherent scopeArena := fun _ _ => Iff.rfl
  have hFactive : Factive scopeArena := by
    intro w r f hr
    cases r with
    | inl r =>
      cases f with
      | inl f =>
        cases r with
        | ground =>
          cases f with
          | ground => exact Bool.noConfusion hr
          | choice => exact ⟨True.intro, hr⟩
        | choice => cases f <;> exact False.elim hr
      | inr _ => exact False.elim hr
    | inr _ => cases f <;> exact False.elim hr
  have hIrreflexive : IrreflexiveContingent scopeArena := by
    intro w r _ hr
    cases r with
    | inl r =>
      cases r with
      | ground => exact Bool.noConfusion hr
      | choice => exact hr
    | inr _ => exact hr
  have hChoice : ContingentAt scopeArena.ontic (false, false) .choice :=
    ⟨rfl, (true, false), True.intro, Bool.noConfusion⟩
  have hEvent : Contingent scopeArena (false, false) (.inr ()) :=
    ⟨rfl, (false, true), True.intro, Bool.noConfusion⟩
  have hEventUnexplained : ¬ Explained scopeArena (false, false) (.inr ()) := by
    intro ⟨r, hr⟩
    cases r <;> exact hr
  have hNotExistence : ¬ ExistenceFacts scopeArena (.inr ()) := by
    intro ⟨x, hx⟩
    change (Sum.inl x : GroundFact ⊕ Unit) = Sum.inr () at hx
    cases hx
  have hRestricted : ContingentExistencePSR scopeArena (false, false) := by
    intro f ⟨x, hx⟩ hf
    cases hx
    cases x with
    | ground =>
      obtain ⟨_, _, _, hAbsent⟩ := hf
      exact (hAbsent True.intro).elim
    | choice => exact ⟨.inl .ground, hf.1⟩
  exact ⟨hCoherent, hFactive, hIrreflexive, hChoice, ⟨.inl .ground, rfl⟩,
    hEvent, hEventUnexplained, hNotExistence,
    ⟨rfl, Bool.noConfusion⟩, ⟨rfl, Bool.noConfusion⟩, hRestricted,
    fun h => hEventUnexplained (h (.inr ()) hEvent)⟩

/-- The selected datum discriminates the same primitive bearer's absence in
every represented accessible world, even though its existence has no reason.
The conclusion deliberately says nothing about knowledge or an independently
justified inventory of epistemic alternatives. -/
theorem bruteBearerControl : BruteBearerControl := by
  have hCoherent : Coherent primitiveArena := fun _ _ => Iff.rfl
  have hFactive : Factive primitiveArena := by
    rintro w r f ⟨rfl, rfl, rfl⟩
    exact ⟨True.intro, True.intro⟩
  have hIrreflexive : IrreflexiveContingent primitiveArena := by
    intro w r _ hr
    exact Bool.noConfusion (hr.2.1.symm.trans hr.2.2)
  have hIndependent : ReasonIndependent primitiveArena := by
    rintro w r f ⟨rfl, rfl, rfl⟩ _ hSame
    exact (hSame .b True.intro).mp True.intro
  have hBearer : ContingentAt primitiveArena.ontic .a false :=
    ⟨True.intro, .c, True.intro, fun h => h⟩
  have hDetector : ContingentAt primitiveArena.ontic .a true :=
    ⟨True.intro, .b, True.intro, fun h => h⟩
  have hUnexplained : ¬ Explained primitiveArena .a false := by
    intro ⟨r, hr⟩
    exact Bool.noConfusion hr.2.2
  have hEvidence : EvidenceTrue primitiveArena primitiveInquiry := by
    rintro w e p ⟨rfl, rfl, rfl⟩
    exact True.intro
  have hTracks : ∀ v, Access primitiveArena .a v →
      primitiveArena.holds v true → primitiveArena.holds v false := by
    intro v _ hDatum
    cases v with
    | a => exact True.intro
    | b => exact True.intro
    | c => exact hDatum
  exact ⟨hCoherent, hFactive, hIrreflexive, hIndependent, hBearer, hDetector,
    hUnexplained, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    hEvidence, hTracks, fun h => hUnexplained (h false ⟨false, rfl⟩ hBearer)⟩

end TruthCore.Results.Explanation.ContingentExistenceScope
