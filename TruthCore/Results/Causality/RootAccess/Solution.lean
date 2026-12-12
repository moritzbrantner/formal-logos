module

public import TruthCore.Causality.RootAccess

@[expose] public section

namespace TruthCore.Results.Causality.RootAccess
open TruthCore.Case.Catholicism
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.RootAccuracy
open TruthCore.Causality.RootAccess
open TruthCore.Causality.RootAccess.TestAccess
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.EpistemicReasons
open TruthCore.Logic.FoundationPreference
open TruthCore.Explanation.InquiryPresence

theorem witness {B I R : Type} [Preorder R] (name : B → Prop) (f : Frame)
    (a : f.Agent) (content : Bool ↪ f.Content) (against : Bool ↪ f.Consideration)
    (rank : I → (Bool → Prop) → R)
    (judgment : BeliefComparison name f)
    (test : Application name f a content against rank) :
    ThereAreEpistemicReasons f.Reason := by
  exact ⟨a, content true,
    (judgment I R a content against rank test.1 test.2.1 test.2.2).2.1⟩

private theorem role {B : Type} (name : B → Prop) (seen : Set B) :
    OrdinaryDefinition (sample name seen) ∧ ConsiderationPresentation (sample name seen) := by
  constructor
  · intro _ _ _
    exact ⟨fun h => ⟨trivial, trivial, h⟩, fun h => h.2.2⟩
  · intro _ _
    exact ⟨fun h => ⟨false, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

private theorem found {B : Type} (name : B → Prop) (seen : Set B)
    (hit : ∃ x ∈ seen, name x) : calibrated name seen := by
  obtain ⟨x, hx', hx⟩ := hit
  have yes : GodExists name := ⟨x, hx⟩
  have hit' : ∃ x ∈ seen, name x := ⟨x, hx', hx⟩
  refine ⟨Iff.rfl, Iff.rfl, ⟨()⟩, fun _ _ _ h => h.1, ?_⟩
  intro b _ c _
  refine ⟨trivial, trivial, ?_⟩
  change ((b = true ∧ ∃ x ∈ seen, name x) ∧ c = false) ↔
    ∀ _ : Unit, ¬ Maximal
      (· ∈ ({accuracy (GodExists name) (some b), accuracy (GodExists name) (some c)} :
        Set (Bool → Prop))) (accuracy (GodExists name) (some c))
  constructor
  · rintro ⟨⟨rfl, _⟩, rfl⟩ _ hm
    exact hm.2 (Or.inl rfl) (fun _ _ => yes) true yes yes
  · intro h
    have ne : b ≠ c := by
      rintro rfl
      apply h ()
      refine ⟨Or.inl rfl, ?_⟩
      rintro _ (rfl | rfl) _ <;> exact le_rfl
    have nc : c ≠ true := by
      rintro rfl
      exact h () ⟨Or.inr rfl, fun _ _ _ _ _ => yes⟩
    cases b <;> cases c <;> first | exact ⟨⟨rfl, hit'⟩, rfl⟩ | exact (ne rfl).elim | exact (nc rfl).elim

theorem control : TestAccess.Control := by
  have general : ∀ (B : Type) (name : B → Prop) (seen : Set B),
      let f := sample name seen
      OrdinaryDefinition f ∧ ConsiderationPresentation f ∧ Licensed f ∧
        (NoDenial name → (calibrated name seen ↔ ∃ x ∈ seen, name x)) := by
    intro B name seen
    obtain ⟨ordinary, present⟩ := role name seen
    have standard := TruthCore.Results.Logic.FoundationPreference.license _ ordinary present
    refine ⟨ordinary, present, standard, fun nn => ⟨?_, found name seen⟩⟩
    intro app
    have comparative := RootAccuracy.comparative name _ (RootAccuracy.againstDenial name nn) standard
    obtain ⟨_, _, h⟩ := witness name _ _ _ _ _ comparative app
    exact h.2
  refine ⟨general, ?_⟩
  let name := Test.described True
  have miss : ¬ name true := fun h => h.1.2 false ⟨rfl, rfl, trivial⟩
  obtain ⟨_, _, _, _, nn, _, _, answer⟩ := RootJudgment.casesAtTwo True
  have yes : GodExists name := answer.mpr (.inl trivial)
  have yesFalse : name false := by
    obtain ⟨(_|_), h⟩ := yes
    · exact h
    · exact (miss h).elim
  have absent : ¬ ∃ x ∈ ({true} : Set Bool), name x := by
    rintro ⟨x, e, h⟩
    exact miss ((show x = true from e) ▸ h)
  refine ⟨yes, found name _ ⟨false, rfl, yesFalse⟩,
    fun app => absent (((general Bool name {true}).2.2.2 nn).mp app),
    ⟨(), true, rfl, false, rfl, yesFalse⟩, ?_⟩
  exact fun ⟨_, _, h⟩ => absent h.2

end TruthCore.Results.Causality.RootAccess
