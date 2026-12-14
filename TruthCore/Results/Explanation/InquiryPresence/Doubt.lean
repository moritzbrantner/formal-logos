module

public import TruthCore.Results.Explanation.InquiryPresence.Solution
public import TruthCore.Results.Explanation.RepresentedOccurrence.Solution
public import TruthCore.Results.Logic.EpistemicReasonBearer.Solution
public import TruthCore.Results.Logic.AssertionRetorsion.Solution
public import TruthCore.Logic.FirstPersonWitness

/-! Worked application of the two accuracy aims to 56f68b40.
The reason predicate describes the attribution of a reason to believe.
Permission to answer a question is a separate, external comparison.
See docs/notes/inquiry-presence.md. Analyst example, attribution deferred. -/

@[expose] public section

namespace TruthCore.Results.Explanation.InquiryPresence.Doubt

open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Round3CogitoBase (DoubtIsPerformed PerformedDoubtIsThought)
open TruthCore.Explanation.ExistencePSR (Model)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.EpistemicReasonBearer (ReasonBearerPresentAt)
open TruthCore.Logic.EpistemicReasons (EpistemicNihilism ThereAreEpistemicReasons)
open TruthCore.Logic.FirstPersonWitness.Control (marked realizes)
open TruthCore.Ontology.ConcreteAbstract (HasEsseInRe)

/-- Candidate true represents the subject, false the episode.
An assessment admits precisely its named candidate, if any. -/
def scene (s : Option Bool) : Model Unit Bool where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun _ b => s = some b
             Causes := fun _ _ _ => False }
  explains := fun _ _ _ => False

def reason (s : Option Bool) (_ _ : Unit) : Prop := s = some true

def act (s : Option Bool) (b : Bool) (_ : Unit) : Prop := s = some b

abbrev populated (s : Option Bool) :=
  InhabitedConcreteAt (scene s).ontic (HasEsseInRe (act s) ()) ()

/-- Same performed doubt throughout. On the first two assessments, neither
account of presence works throughout, yet the sole permitted answer is yes.
Admitting the third inventory removes that preference. -/
theorem comparison :
    let live := Set.range (@some Bool)
    let represented := fun s => OccurringThoughtIsRepresentedAsExisting marked
      ((scene s).ontic.ExistsAt ()) (fun _ => false)
    DoubtIsPerformed marked marked ∧ PerformedDoubtIsThought marked marked marked realizes ∧
    (∀ s, ExistingInActAt (scene s).ontic (act s) () () ∧
      ReasonBearerPresentAt (reason s) (fun _ => true) (scene s).ontic ()) ∧
    (∀ s, ThereAreEpistemicReasons (reason s) ↔ s = some true) ∧
    (∀ s, represented s ↔ s = some false) ∧
    EpistemicNihilism (reason (some false)) ∧ EpistemicNihilism (reason none) ∧
    (¬ ∃ b, ∀ s ∈ live, (scene s).ontic.ExistsAt () b) ∧
    AssentRequired live populated ∧ ¬ populated none ∧
    (∀ answer, Permitted Set.univ populated answer) := by
  intro live represented
  have made : DoubtIsPerformed marked marked := ⟨(), trivial, trivial⟩
  have realized : PerformedDoubtIsThought marked marked marked realizes :=
    fun _ _ _ => ⟨(), trivial, trivial⟩
  have present (s) : ReasonBearerPresentAt (reason s) (fun _ => true) (scene s).ontic () :=
    fun _ _ h => h
  have classify (s) : ExistingInActAt (scene s).ontic (act s) () () := fun _ h => h
  have bySubject : populated (some true) :=
    Logic.EpistemicReasonBearer.populationFromReasons (reason (some true))
      (fun _ => true) _ _ _ _ ⟨(), (), rfl⟩
      (present _) (classify _)
  have byEpisode : populated (some false) := by
    obtain ⟨a, performed, doubts⟩ := made
    obtain ⟨e, here, _⟩ := realized a performed doubts
    exact RepresentedOccurrence.concretePopulation (scene (some false)) () _ _
      (Logic.AssertionRetorsion.existenceFromOccurrence marked _ (fun _ => false)
        ⟨e, here⟩ (fun _ _ => rfl)) (classify _)
  have empty : ¬ populated none := by
    rintro ⟨b, _, h⟩
    cases (show none = some b from h)
  refine ⟨made, realized, fun s => ⟨classify s, present s⟩,
    fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(), (), h⟩⟩,
    fun _ => ⟨fun h => h () trivial, fun h _ _ => h⟩,
    fun _ _ h => Bool.false_ne_true (Option.some.inj h), fun _ _ h => (by cases h), ?_,
    (inquiry.1 _ live populated ⟨some true, true, rfl⟩).mpr ?_, empty,
    inquiry.2.1 _ Set.univ populated ⟨some false, trivial, byEpisode⟩ ⟨none, trivial, empty⟩⟩
  · rintro ⟨b, h⟩
    have l : some true = some b := h _ ⟨true, rfl⟩
    have r : some false = some b := h _ ⟨false, rfl⟩
    exact Bool.false_ne_true (Option.some.inj (r.trans l.symm))
  · rintro _ ⟨b, rfl⟩
    cases b
    · exact byEpisode
    · exact bySubject

end TruthCore.Results.Explanation.InquiryPresence.Doubt
