module

public import TruthCore.Explanation.InquiryPresence
public import TruthCore.Results.Causality.ConcreteExistentialSupply.Solution
public import TruthCore.Results.Causality.GroundedOccupantRegress.Solution
public import TruthCore.Results.Explanation.ContributionDescent.Solution
public import TruthCore.Results.Explanation.RepresentedOccurrence.Solution
public import TruthCore.Results.Logic.AssertionRetorsion.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.InquiryPresence

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.ContingentBeingNode (EveryActualConcreteNecessaryAt)
open TruthCore.Causality.ConcreteExistentialSupply (ActualConcreteSupply graph)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ActualPopulationApplications (necessaryOrContingentFromActual)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.EmptyHistoryCausalAvailability (necessaryOfActualNoncontingent)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.InquiryPresence
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (ContingentAt)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.CogitoSubject (ThoughtOccurs)
open TruthCore.Logic.ParetoDominance (StrictInEvery)

private theorem existenceFact {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hCoh : Coherent (arenaOn m holds exist explains)) (x : B)
    (hx : ContingentAt m.ontic w x) :
    SomeContingentExistenceAt (arenaOn m holds exist explains) w :=
  ⟨x, failure_transport m.ontic.frame.access w (fun v => holds v (exist x))
    (fun v => m.ontic.ExistsAt v x) (fun v _ => (hCoh v x).mp)
    ((hCoh w x).mpr hx.1) hx.2⟩

theorem fromPresence {W B F : Type} (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (hPop : InhabitedConcreteAt m.ontic m.concrete w)
    (hEM : ExcludedMiddle)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hDet : DeterminationAt (arenaOn m holds exist explains) w m.concrete)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w) :
    NecessaryConcreteAt m w := by
  rcases necessaryOrContingentFromActual m w hPop hEM with hn | ⟨x, _, hx⟩
  · exact hn
  · exact ContributionDescent.necessaryConcrete m holds exist explains w hCoh hDet hEarlier
      (existenceFact m holds exist explains w hCoh x hx)

private theorem perfect {S : Type} {live : Set S} {p : S → Prop}
    {s : S} {a : Option Bool} (hs : s ∈ live) (ha : ∀ i, accuracy (p s) a i) :
    Permitted live p a := by
  rintro ⟨b, _, h⟩
  exact (h s hs).2 (fun i _ => ha i)

/-- The affirmative answer improves on each different answer in every
admitted assessment, including withholding and the exact negation. -/
theorem preferYes {S : Type} {live : Set S} {p : S → Prop}
    (h : ∀ s ∈ live, p s) (a : Option Bool) (hn : a ≠ some true) :
    StrictInEvery live (fun s => accuracy (p s)) (some true) a := by
  intro s hs
  refine ⟨fun _ _ => h s hs, ?_⟩
  intro hle
  have right : accuracy (p s) a true := hle true (h s hs)
  cases a with
  | none => exact Bool.noConfusion right
  | some b =>
    cases b with
    | false => exact right (h s hs)
    | true => exact hn rfl

private theorem criterion (S : Type) (live : Set S) (p : S → Prop) (hne : live.Nonempty) :
    AssentRequired live p ↔ ∀ s ∈ live, p s := by
  constructor
  · intro h s hs
    by_contra hn
    have := (h (some false)).mp (perfect hs (fun _ => hn))
    cases this
  · intro h a
    constructor
    · intro ha
      by_contra hn
      apply ha
      exact ⟨some true, Set.mem_univ _, preferYes h a hn⟩
    · rintro rfl
      obtain ⟨s, hs⟩ := hne
      exact perfect hs (fun _ => h s hs)

private theorem mixed (S : Type) (live : Set S) (p : S → Prop)
    (yes : ∃ s ∈ live, p s) (no : ∃ s ∈ live, ¬ p s) (a : Option Bool) :
    Permitted live p a := by
  obtain ⟨s, hs, hp⟩ := yes
  obtain ⟨t, ht, hn⟩ := no
  match a with
  | some true => exact perfect hs (fun _ => hp)
  | some false => exact perfect ht (fun _ => hn)
  | none =>
    rintro ⟨b, _, h⟩
    match b with
    | none => exact (h s hs).2 le_rfl
    | some true => exact hn ((h t ht).1 false rfl)
    | some false => exact (h s hs).1 false rfl hp

theorem inquiry : InquiryTest := by
  refine ⟨criterion, mixed, ?_⟩
  intro S E Occurs Performs s₀ actual counts live
  have hne : live.Nonempty := ⟨s₀, actual⟩
  have occ (s : S) (hs : s ∈ live) : ThoughtOccurs (Occurs s) :=
    (TruthCore.Logic.InquiryPresuppositions.observedEpisodeOccurs Occurs Performs s hs counts).1
  refine ⟨occ s₀ actual, (criterion S live _ hne).mpr occ, ?_⟩
  intro B present rep hRep
  exact (criterion S live _ hne).mpr fun s hs =>
    TruthCore.Results.Logic.AssertionRetorsion.existenceFromOccurrence
      (Occurs s) (present s) (rep s) (occ s hs) (hRep s hs)

theorem population : PopulationTest := by
  intro S W B R live o g act esse w hne hPresent hAct m
  have pop (s : S) (hs : s ∈ live) : InhabitedConcreteAt (o s) (m s).concrete (w s) := by
    let model : TruthCore.Explanation.ExistencePSR.Model W B :=
      ⟨o s, fun _ _ _ => False⟩
    have existsHere := (inquiry.1 S live _ hne).mp hPresent s hs
    exact RepresentedOccurrence.concretePopulation model (w s) (act s) esse
      (RepresentedOccurrence.population model (w s) existsHere) (hAct s hs)
  refine ⟨(inquiry.1 S live _ hne).mpr pop, ?_⟩
  intro F holds exist explains hEM hCoh hDet hEarlier
  exact (inquiry.1 S live _ hne).mpr fun s hs =>
    fromPresence (m s) (holds s) (exist s) (explains s) (w s) (pop s hs) hEM
      (hCoh s hs) (hDet s hs) (hEarlier s hs)

private theorem regress {W B : Type} (m : Profile W B) (w : W)
    (hn : EveryActualConcreteNecessaryAt m w) (hnot : ¬ NecessaryActualRootAt m w)
    (hac : ActualConcreteGroundingAcyclicAt m w) :
    ∀ x, AnchoredConcreteGroundingRegress m w x := by
  intro x
  rcases TruthCore.Results.Causality.WorldSourceRegress.source_or_regress
      (graph m w) hac x with ⟨y, _, hy⟩ | h
  · apply False.elim
    apply hnot
    refine ⟨y.val, ⟨y.property, ?_⟩, hn _ y.property.1 y.property.2⟩
    exact fun z hz => hy ⟨⟨z, hz.1, hz.2.1⟩, hz.2.2⟩
  · exact h

theorem roots : RootTest := by
  have supply := TruthCore.Results.Causality.ConcreteExistentialSupply.supplyRootEquivalence
  constructor
  · intro W B F m w holds exist explains hEM hCoh hDet hEarlier hPath
    have noFact (h : ¬ NecessaryActualRootAt m w) :
        ¬ SomeContingentExistenceAt (arenaOn m holds exist explains) w :=
      fun hi => h (ContributionDescent.actualRoot m holds exist explains w
        hCoh hDet hEarlier hi hPath)
    have allNecessary (h : ¬ NecessaryActualRootAt m w) : EveryActualConcreteNecessaryAt m w :=
      fun x hc he => necessaryOfActualNoncontingent (arenaOn m holds exist explains)
        m.concrete w x hEM
        (fun y _ hy => noFact h (existenceFact m holds exist explains w hCoh y hy)) hc he
    refine ⟨⟨?_, ?_⟩, fun h => ⟨noFact h, allNecessary h, regress m w (allNecessary h) h⟩⟩
    · rintro ⟨x, hx, _⟩ _
      exact (supply W B m w).mpr ⟨x, hx⟩
    · intro h
      rcases hEM (NecessaryActualRootAt m w) with hr | hr
      · exact hr
      · have hn := allNecessary hr
        obtain ⟨x, hx⟩ := (supply W B m w).mp (h hn)
        exact ⟨x, hx, hn x hx.1.1 hx.1.2⟩
  · intro m A
    obtain ⟨hNat, hCover, hac, _⟩ :=
      TruthCore.Results.Causality.GroundedOccupantRegress.successorControl
    have hn : EveryActualConcreteNecessaryAt m () := fun _ _ _ _ _ => trivial
    have hnot : ¬ NecessaryActualRootAt m () := by
      rintro ⟨x, hx, _⟩
      obtain ⟨y, hy⟩ := hCover x hx.1 (hNat x hx.1.2 hx.1.1)
      exact hx.2 y hy
    have noFact : ¬ SomeContingentExistenceAt A () := by
      rintro ⟨_, _, _, _, h⟩
      exact h trivial
    refine ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => ⟨trivial, trivial⟩,
      fun h => (noFact h).elim, fun x h => (noFact ⟨x, h⟩).elim, ?_, hac, hn,
      ⟨0, trivial, trivial, hn 0 trivial trivial⟩, hnot, ?_, regress m () hn hnot hac⟩
    · rintro _ _ _ ⟨y, hy⟩
      exact ⟨y, hy, .single hy.2.2⟩
    · intro h
      obtain ⟨x, hx⟩ := (supply Unit Nat m ()).mp h
      exact hnot ⟨x, hx, hn x hx.1.1 hx.1.2⟩

end TruthCore.Results.Explanation.InquiryPresence
