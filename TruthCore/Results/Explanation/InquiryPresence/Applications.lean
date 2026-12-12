module

public import TruthCore.Results.Explanation.InquiryPresence.Solution

/-! A performance without a bearer assignment. Both assessments represent
the episode by 0. Keep every existence fact and vary one edge, also used
as the corresponding reason. All roles are stipulated. -/

@[expose] public section

namespace TruthCore.Results.Explanation.InquiryPresence

open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Causality.GroundedOccupantRegress (successorProfile)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.InquiryPresence
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.CogitoSubject (ThoughtOccurs EveryThoughtHasSubject)

open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.German.Kant.CosmologicalInference (Ontic)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting)
open TruthCore.Logic.CogitoEsse (profile)
open TruthCore.Logic.ParetoDominance (StrictInEvery)

/-- Both questions use the same assessments. The first preference does
not require the further premises of the second. -/
theorem fromInquiry {S E W B R : Type} (Occurs Performs : S → E → Prop) (s₀ : S)
    (o : S → Ontic W B) (g : S → W → B → B → Prop) (act : S → B → R → Prop)
    (esse : R) (w : S → W) (rep : S → E → B)
    (actual : ∃ e, Performs s₀ e) (counts : ∀ s e, Performs s e → Occurs s e)
    (represented : ∀ s, (∃ e, Performs s e) →
      OccurringThoughtIsRepresentedAsExisting (Occurs s) ((o s).ExistsAt (w s)) (rep s))
    (contract : ∀ s, (∃ e, Performs s e) → ExistingInActAt (o s) (act s) esse (w s)) :
    let live := {s | ∃ e, Performs s e}
    let m := fun s => profile (o s) (g s) (act s) esse
    let prefer := fun p : S → Prop =>
      ∀ a, a ≠ some true → StrictInEvery live (fun s => accuracy (p s)) (some true) a
    prefer (fun s => InhabitedConcreteAt (o s) (m s).concrete (w s)) ∧
    ∀ (F : Type) (holds : S → W → F → Prop) (exist : S → B → F)
      (explains : S → W → F → F → Prop), ExcludedMiddle →
      (∀ s ∈ live, Coherent (arenaOn (m s) (holds s) (exist s) (explains s))) →
      (∀ s ∈ live, DeterminationAt (arenaOn (m s) (holds s) (exist s) (explains s))
        (w s) (m s).concrete) →
      (∀ s ∈ live, ContingentExistenceHasAncestor (m s) (holds s) (exist s)
        (explains s) (w s)) →
      prefer (fun s => NecessaryConcreteAt (m s) (w s)) := by
  intro live m prefer
  have hne : live.Nonempty := ⟨s₀, actual⟩
  have presence := (inquiry.2.2 S E Occurs Performs s₀ actual counts).2.2
    B (fun s => (o s).ExistsAt (w s)) rep represented
  obtain ⟨pop, nec⟩ := population S W B R live o g act esse w hne presence contract
  refine ⟨preferYes ((inquiry.1 S live _ hne).mp pop), ?_⟩
  intro F holds exist explains hEM hCoh hDet hEarlier
  exact preferYes ((inquiry.1 S live _ hne).mp
    (nec F holds exist explains hEM hCoh hDet hEarlier))

namespace Example

def performs (_ : Bool) (_ : Unit) : Prop := True

def act (_ : Nat) (_ : Unit) : Prop := True

def edge : Bool → Unit → Nat → Nat → Prop
  | false => successorProfile.grounds
  | true => fun w y x => successorProfile.grounds w y x ∧ x ≠ 0

def scene (s : Bool) :=
  TruthCore.Logic.CogitoEsse.profile successorProfile.ontic (edge s) act ()

def arena (s : Bool) := arenaOn (scene s) successorProfile.ontic.ExistsAt id (edge s)

def live : Set Bool := {s | ∃ e, performs s e}

theorem sharedInquiry (hEM : ExcludedMiddle) :
    (∀ s, ¬ EveryThoughtHasSubject (performs s) (fun (_ : Nat) _ => False)) ∧
    AssentRequired live (fun s => ThoughtOccurs (performs s)) ∧
    AssentRequired live (fun s => InhabitedConcreteAt (scene s).ontic (scene s).concrete ()) ∧
    AssentRequired live (fun s => NecessaryConcreteAt (scene s) ()) ∧
    (∀ s, Coherent (arena s) ∧ DeterminationAt (arena s) () (scene s).concrete ∧
      ContingentExistenceHasAncestor (scene s) successorProfile.ontic.ExistsAt id (edge s) () ∧
      NecessarySupportHasReasonPath (scene s) () id (edge s)) ∧
    NecessaryActualRootAt (scene true) () ∧ ¬ NecessaryActualRootAt (scene false) () ∧
    ∀ a, Permitted live (fun s => NecessaryActualRootAt (scene s) ()) a := by
  have both (s : Bool) : s ∈ live := ⟨(), trivial⟩
  obtain ⟨_, thought, rep⟩ :=
    inquiry.2.2 Bool Unit performs performs false (both false) (fun _ _ h => h)
  have present := rep Nat (fun _ => successorProfile.ontic.ExistsAt ())
    (fun _ _ => 0) (fun _ _ _ _ => trivial)
  obtain ⟨pop, necessary⟩ := population Bool Unit Nat Unit live
    (fun _ => successorProfile.ontic) edge (fun _ => act) () (fun _ => ())
    ⟨false, both false⟩ present (fun _ _ _ _ => trivial)
  have coh (s : Bool) : Coherent (arena s) := fun _ _ => Iff.rfl
  have noFact (s : Bool) : ¬ SomeContingentExistenceAt (arena s) () := by
    rintro ⟨_, _, _, _, h⟩
    exact h trivial
  have det (s : Bool) : DeterminationAt (arena s) () (scene s).concrete :=
    fun h => (noFact s h).elim
  have anc (s : Bool) :
      ContingentExistenceHasAncestor (scene s) successorProfile.ontic.ExistsAt id (edge s) () :=
    fun x h => (noFact s ⟨x, h⟩).elim
  have yes : NecessaryActualRootAt (scene true) () :=
    ⟨0, ⟨⟨trivial, trivial⟩, fun _ h => h.2.2.2 rfl⟩, fun _ _ => trivial⟩
  have no : ¬ NecessaryActualRootAt (scene false) () := roots.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, thought, pop, necessary Nat (fun _ => successorProfile.ontic.ExistsAt)
    (fun _ => id) edge hEM (fun s _ => coh s) (fun s _ => det s) (fun s _ => anc s),
    fun s => ⟨coh s, det s, anc s, ?_⟩, yes, no, ?_⟩
  · intro _ h
    obtain ⟨_, hFalse⟩ := h () trivial
    exact hFalse
  · rintro _ _ _ ⟨y, hy⟩
    exact ⟨y, hy, .single hy.2.2⟩
  · exact inquiry.2.1 Bool live _ ⟨true, both true, yes⟩ ⟨false, both false, no⟩

/-- Keep the same occurrence but compare two inventories. In the first
use the omitted-representation control. In the second admit the sole
candidate. The fact premises stay fixed in status. -/
def inventory (P : Unit → Prop) (s : Bool) :=
  let here := s = true ∨ P ()
  profile (TruthCore.Logic.CogitoConcrete.unitOntic here) (fun _ _ _ => False)
    (fun _ _ : Unit => here) ()

theorem representationTest :
    ∃ (Occurs P : Unit → Prop) (rep : Unit → Unit),
      let m := inventory P
      AssentRequired (Set.univ : Set Bool) (fun _ => ThoughtOccurs Occurs) ∧
      (∀ s, OccurringThoughtIsRepresentedAsExisting Occurs ((m s).ontic.ExistsAt ()) rep ↔
        s = true) ∧
      (∀ s, ExistingInActAt (m s).ontic (fun _ _ : Unit => s = true ∨ P ()) () () ∧
        Coherent (arenaOn (m s) (m s).ontic.ExistsAt id (m s).grounds) ∧
        DeterminationAt (arenaOn (m s) (m s).ontic.ExistsAt id (m s).grounds) () (m s).concrete ∧
        ContingentExistenceHasAncestor (m s) (m s).ontic.ExistsAt id (m s).grounds ()) ∧
      (∀ a, Permitted Set.univ (fun s => InhabitedConcreteAt (m s).ontic (m s).concrete ()) a) ∧
      (∀ a, Permitted Set.univ (fun s => NecessaryConcreteAt (m s) ()) a) := by
  obtain ⟨_, _, _, _, ⟨Occurs, P, rep, occurs, empty, _⟩⟩ :=
    TruthCore.Results.Logic.AssertionRetorsion.controls
  refine ⟨Occurs, P, rep, ?_⟩
  intro m
  have absent (x : Unit) : ¬ (m false).ontic.ExistsAt () x :=
    fun h => empty ⟨(), h.resolve_left (by decide)⟩
  refine ⟨(inquiry.1 Bool Set.univ _ Set.univ_nonempty).mpr (fun _ _ => occurs),
    ?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · intro h
      obtain ⟨e, he⟩ := occurs
      exact (h e he).resolve_right (fun hp => empty ⟨(), hp⟩)
    · exact fun hs _ _ => Or.inl hs
  · intro s
    have noFact :
        ¬ SomeContingentExistenceAt (arenaOn (m s) (m s).ontic.ExistsAt id (m s).grounds) () := by
      rintro ⟨_, h, ⟨⟩, _, hn⟩
      exact hn h
    exact ⟨fun _ h => h, fun _ _ => Iff.rfl, fun h => (noFact h).elim,
      fun x h => (noFact ⟨x, h⟩).elim⟩
  · exact inquiry.2.1 Bool Set.univ _ ⟨true, trivial, (), Or.inl rfl, Or.inl rfl⟩
      ⟨false, trivial, fun ⟨x, _, h⟩ => absent x h⟩
  · exact inquiry.2.1 Bool Set.univ _
      ⟨true, trivial, (), Or.inl rfl, Or.inl rfl, fun _ _ => Or.inl rfl⟩
      ⟨false, trivial, fun ⟨x, _, h, _⟩ => absent x h⟩

end Example

end TruthCore.Results.Explanation.InquiryPresence
