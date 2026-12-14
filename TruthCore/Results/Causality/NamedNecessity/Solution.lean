module

public import TruthCore.Causality.NamedNecessity
public import TruthCore.Results.Causality.ActualAncestralSource.Solution
public import TruthCore.Results.Causality.NecessaryClassicalGodRootControl.Solution
public import TruthCore.Results.Causality.GradesAtBeingRoutes.Solution
public import TruthCore.Results.Causality.RootSupplyInterface.Solution

@[expose] public section
namespace TruthCore.Results.Causality.NamedNecessity
open TruthCore.Case.Catholicism
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.ActualAncestralSource (GodReachesActualConcreta)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NamedNecessity
open TruthCore.Modal.ModalOntologicalCase (NecessaryGodConcreteAt)
open TruthCore.Logic (ExcludedMiddle)

theorem necessary {W : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (hGod : GodExists σ.IsGod) (hReach : GodReachesActualConcreta m w σ.IsGod)
    (hRoot : ActualRootExistsAt m w) (hDep : EveryContingentGroundedAt m w)
    (em : ExcludedMiddle) : NecessaryGodConcreteAt σ m w := by
  obtain ⟨g, hg⟩ := hGod
  obtain ⟨n, hn⟩ := hRoot
  obtain rfl := ActualAncestralSource.namedRootOfReach m w σ.IsGod hReach g n hg hn
  refine ⟨g, hg, hn.1.1, hn.1.2, fun v hv => ?_⟩
  rcases em (m.ontic.ExistsAt v g) with h | h
  · exact h
  · obtain ⟨y, hy⟩ := hDep g hn.1.1 hn.1.2 ⟨hn.1.2, v, hv, h⟩
    exact (hn.2 y hy).elim

theorem dependence {W : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (hNecessary : NecessaryGodConcreteAt σ m w)
    (hReach : GodReachesActualConcreta m w σ.IsGod) : EveryContingentGroundedAt m w := by
  obtain ⟨g, hg, _, _, hnec⟩ := hNecessary
  rintro x hc hx ⟨_, v, hv, absent⟩
  have p := hReach g hg x ⟨hc, hx⟩
  cases p with
  | refl => exact (absent (hnec v hv)).elim
  | tail _ edge => exact ⟨_, edge⟩

open TruthCore.Causality.NecessaryClassicalGodRootControl (signature)
open TruthCore.Causality.RootPositiveIntellectWillControl (prior component)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessarySenseFork (RootFacts NecessaryRootBoxK)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

theorem variation : Variation := by
  intro other
  let m := scene other
  have present : ∀ x, m.ontic.ExistsAt false x := fun _ => Or.inl rfl
  have source : ActualRoot m false .source := by
    refine ⟨⟨trivial, present _⟩, ?_⟩
    rintro y ⟨_, _, _, _, h⟩
    simp [prior, transferCause] at h
  have reach : GodReachesActualConcreta m false signature.IsGod := by
    intro g hg x _
    change g = TransferRole.source at hg
    subst g
    rcases Classical.em (x = .source) with rfl | h
    · exact .refl
    · exact .single ⟨trivial, present _, present _, present _, Or.inl ⟨rfl, h⟩⟩
  have checks := NecessaryClassicalGodRootControl.checks Classical.em
  obtain ⟨old, _, _, _, _, naming, _, _⟩ := checks.2.1
  obtain ⟨_, _, _, _, _, _, grades, being, _, _, transfer, _, _, _, parts, _, _⟩ := old
  have named := GradesAtBeingRoutes.existenceOnlyGodExistsAtBeing m false
    transferAct (transferMore true) (transferCause true) false prior component signature.IsGod
    ⟨.source, source.1⟩
    (RootSupplyInterface.wholeRosterOfActualRootExists m false ⟨_, source⟩)
    Classical.em (fun _ _ _ h => ⟨trivial, present _, present _, present _, h⟩)
    TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.separator.1.1
    (fun _ _ => trivial) (fun _ _ _ _ h => ⟨trivial, present _, present _, present _, h⟩)
    grades being transfer parts naming
  obtain ⟨_, _, _, _, _, hg, nine, hfield⟩ := checks.2.2.1
  have facts : RootFacts signature m false .source := ⟨source, hg, nine.2.2.2.1, hfield⟩
  have survives : NecessaryAt m.ontic false .source ↔ other .source := by
    constructor
    · intro h
      exact (h true trivial).resolve_left (by decide)
    · exact fun h _ _ => Or.inr h
  have iffGod : NecessaryGodConcreteAt signature m false ↔ other .source := by
    constructor
    · rintro ⟨g, h, _, _, hn⟩
      obtain rfl := facts.2.2.1 g h
      exact survives.mp hn
    · exact fun h => ⟨_, hg, trivial, present _, survives.mpr h⟩
  refine ⟨facts, reach, named, ⟨?_, ?_⟩, iffGod, fun cn => ⟨?_, ?_⟩⟩
  · exact fun hd => iffGod.mp
      (necessary signature m false named reach ⟨_, source⟩ hd Classical.em)
  · exact fun h => dependence signature m false (iffGod.mpr h) reach
  · rintro ⟨g, hn, hf⟩
    obtain rfl := facts.2.2.1 g hf.2.1
    exact survives.mp hn
  · exact fun h => ⟨_, survives.mpr h, facts⟩

end TruthCore.Results.Causality.NamedNecessity
