module

public import TruthCore.Results.Causality.RootAccuracy.Solution
public import TruthCore.Results.Logic.FoundationPreference.Solution

/-! An actual application and two readings of the same evidence.
Analyst controls. The investigator records positive instances in a
specified sample. Missing an instance supplies no reason for denial. -/
@[expose] public section

namespace TruthCore.Causality.RootAccess

open TruthCore.Case.Catholicism
open TruthCore.Causality.RootJudgment
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.FoundationPreference
open TruthCore.Explanation.InquiryPresence

/-- Both definite contents have the selected truth conditions and this
particular comparison meets the calibration standard. -/
def Application {B I R : Type} [Preorder R] (name : B → Prop) (f : Frame)
    (a : f.Agent) (content : Bool ↪ f.Content) (against : Bool ↪ f.Consideration)
    (rank : I → (Bool → Prop) → R) : Prop :=
  (f.Holds (content true) ↔ GodExists name) ∧
  (f.Holds (content false) ↔ Denial name) ∧
  Survey f a content against Set.univ (fun b => accuracy (GodExists name) (some b)) rank

namespace TestAccess

/-- Only finding a bearer in the sample favors the positive content in
this comparison. All contents remain assessable and every consideration
applies. Production, reward and preference-independent force are absent. -/
def sample {B : Type} (name : B → Prop) (seen : Set B) : Frame where
  Agent := Unit
  Consideration := Bool
  Content := Bool
  Attitude := Bool
  Preference := Unit
  about := id
  believe := id
  beliefAbout := fun _ => rfl
  Reason := fun _ t => t = true ∧ ∃ x ∈ seen, name x
  CountsAsReason := fun _ r t => (t = true ∧ ∃ x ∈ seen, name x) ∧ r = false
  assessable := fun _ => True
  applies := fun _ _ _ => True
  favors := fun _ r t => (t = true ∧ ∃ x ∈ seen, name x) ∧ r = false
  Holds := fun b => if b then GodExists name else Denial name
  produces := fun _ _ _ => False
  rewards := fun _ _ _ => False
  force := fun _ _ _ _ => False
  actualPreference := fun _ => ()

def calibrated {B : Type} (name : B → Prop) (seen : Set B) : Prop :=
  Application name (sample name seen) () (Function.Embedding.refl Bool)
    (Function.Embedding.refl Bool) (fun _ : Unit => id)

/-- At the same two-candidate interpretation the two nonempty samples
have exactly opposite outcomes on calibration and reason availability.
The truth of the content does not change. -/
def Control : Prop :=
  (∀ (B : Type) (name : B → Prop) (seen : Set B),
    let f := sample name seen
    OrdinaryDefinition f ∧ ConsiderationPresentation f ∧ Licensed f ∧
    (NoDenial name → (calibrated name seen ↔ ∃ x ∈ seen, name x))) ∧
  (let name := Test.described True
   GodExists name ∧ calibrated name {false} ∧ ¬ calibrated name {true} ∧
     TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons (sample name {false}).Reason ∧
     ¬ TruthCore.Logic.EpistemicReasons.ThereAreEpistemicReasons (sample name {true}).Reason)

end TestAccess
end TruthCore.Causality.RootAccess
