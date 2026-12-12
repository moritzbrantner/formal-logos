module

public import TruthCore.Explanation.ActualPopulationApplications
public import TruthCore.Explanation.ContributionDescent
public import TruthCore.Causality.GroundedOccupantRegress
public import TruthCore.Logic.InquiryPresuppositions
public import TruthCore.Logic.CogitoEsse
public import TruthCore.Logic.ParetoDominance

/-! Analyst comparison for #143. An assessment of the evidence can itself
contain many accessible worlds. See docs/notes/inquiry-presence.md. -/

@[expose] public section

namespace TruthCore.Explanation.InquiryPresence

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.ContingentBeingNode (EveryActualConcreteNecessaryAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.ConcreteExistentialSupply (ActualConcreteSupply)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting SomeExistent)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.CogitoEsse (profile)
open TruthCore.Logic.CogitoSubject (ThoughtOccurs)
open TruthCore.Logic.ParetoDominance (CertifiedDominated)

/-- Two aims on one question. At false, avoid error. At true, give a
correct answer. Suspension satisfies just the first aim. For a definite
answer the aims coincide, with ordinary classical truth conditions. -/
def accuracy (p : Prop) : Option Bool → Bool → Prop
  | none => fun i => i = false
  | some true => fun _ => p
  | some false => fun _ => ¬ p

/-- All three answers are available. Reject an answer if some fixed
alternative strictly dominates it at every assessment left live. -/
def Permitted {S : Type} (live : Set S) (p : S → Prop) (a : Option Bool) : Prop :=
  ¬ CertifiedDominated live (fun s => accuracy (p s)) Set.univ a

def AssentRequired {S : Type} (live : Set S) (p : S → Prop) : Prop :=
  ∀ a, Permitted live p a ↔ a = some true

/-- Restrict alternatives to those with a performance. A mere report can
leave both truth values open. The ontic and modal steps have separate inputs. -/
def InquiryTest : Prop :=
  (∀ (S : Type) (live : Set S) (p : S → Prop), live.Nonempty →
    (AssentRequired live p ↔ ∀ s ∈ live, p s)) ∧
  (∀ (S : Type) (live : Set S) (p : S → Prop),
    (∃ s ∈ live, p s) → (∃ s ∈ live, ¬ p s) → ∀ a, Permitted live p a) ∧
  (∀ (S E : Type) (Occurs Performs : S → E → Prop) (s₀ : S),
    (∃ e, Performs s₀ e) → (∀ s e, Performs s e → Occurs s e) →
    let live := {s | ∃ e, Performs s e}
    ThoughtOccurs (Occurs s₀) ∧ AssentRequired live (fun s => ThoughtOccurs (Occurs s)) ∧
    ∀ (B : Type) (present : S → B → Prop) (rep : S → E → B),
      (∀ s ∈ live, OccurringThoughtIsRepresentedAsExisting (Occurs s) (present s) (rep s)) →
      AssentRequired live (fun s => SomeExistent (present s)))

/-- Apply the same rule to the selected world's existence extension,
then to the concrete and modal questions with their respective inputs. -/
def PopulationTest : Prop :=
  ∀ (S W B R : Type) (live : Set S) (o : S → TruthCore.German.Kant.CosmologicalInference.Ontic W B)
    (g : S → W → B → B → Prop) (act : S → B → R → Prop) (esse : R) (w : S → W),
      live.Nonempty → AssentRequired live (fun s => SomeExistent ((o s).ExistsAt (w s))) →
      (∀ s ∈ live, ExistingInActAt (o s) (act s) esse (w s)) →
      let m := fun s => profile (o s) (g s) (act s) esse
      AssentRequired live (fun s => InhabitedConcreteAt (o s) (m s).concrete (w s)) ∧
      ∀ (F : Type) (holds : S → W → F → Prop) (exist : S → B → F)
        (explains : S → W → F → F → Prop), ExcludedMiddle →
        (∀ s ∈ live, Coherent (arenaOn (m s) (holds s) (exist s) (explains s))) →
        (∀ s ∈ live, DeterminationAt (arenaOn (m s) (holds s) (exist s) (explains s))
          (w s) (m s).concrete) →
        (∀ s ∈ live, ContingentExistenceHasAncestor (m s) (holds s) (exist s)
          (explains s) (w s)) →
        AssentRequired live (fun s => NecessaryConcreteAt (m s) (w s))

/-- Under the reason premises, failure to obtain a root confines the
search for a counterexample to a setting with no contingent existence
facts. An acyclic interpretation then has a regress at every actual
concrete individual. The successor interpretation realizes this case. -/
def RootTest : Prop :=
  (∀ (W B F : Type) (m : Profile W B) (w : W) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop), ExcludedMiddle →
    Coherent (arenaOn m holds exist explains) →
    DeterminationAt (arenaOn m holds exist explains) w m.concrete →
    ContingentExistenceHasAncestor m holds exist explains w →
    NecessarySupportHasReasonPath m w exist explains →
    (NecessaryActualRootAt m w ↔
      (EveryActualConcreteNecessaryAt m w → ActualConcreteSupply m w)) ∧
    (¬ NecessaryActualRootAt m w →
      ¬ SomeContingentExistenceAt (arenaOn m holds exist explains) w ∧
      EveryActualConcreteNecessaryAt m w ∧
      (ActualConcreteGroundingAcyclicAt m w → ∀ x, AnchoredConcreteGroundingRegress m w x))) ∧
  (let m := successorProfile
   let A := arenaOn m m.ontic.ExistsAt id m.grounds
   Coherent A ∧ Factive A ∧ DeterminationAt A () m.concrete ∧
   ContingentExistenceHasAncestor m m.ontic.ExistsAt id m.grounds () ∧
   NecessarySupportHasReasonPath m () id m.grounds ∧
   ActualConcreteGroundingAcyclicAt m () ∧
   EveryActualConcreteNecessaryAt m () ∧ NecessaryConcreteAt m () ∧
   ¬ NecessaryActualRootAt m () ∧ ¬ ActualConcreteSupply m () ∧
   (∀ x, AnchoredConcreteGroundingRegress m () x))

end TruthCore.Explanation.InquiryPresence
