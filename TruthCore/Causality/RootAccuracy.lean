module

public import TruthCore.Results.Causality.RootJudgment.Solution
public import TruthCore.Explanation.InquiryAccuracy
public import TruthCore.Logic.FoundationPreference

/-! What survives under two standards for an answer about GOD_4?
Analyst formulations. The pointwise comparisons and positive reasons
to believe have different hypotheses. -/
@[expose] public section

namespace TruthCore.Causality.RootAccuracy
open TruthCore.Logic.ParetoDominance
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.FoundationPreference
open TruthCore.Explanation.InquiryPresence
open TruthCore.Case.Catholicism
open TruthCore.Causality.RootJudgment

/-- On one assessment, an answer passes if no strict improvement exists.
This negative condition does not supply a proof of a winning comparison. -/
def sole (p : Prop) : Prop :=
  AssentRequired (Set.univ : Set Unit) (fun _ => p)

/-- Compare a refusal to answer with an outright negative, and compare
both definite answers. -/
def AgainstDenial {B : Type} (name : B → Prop) : Prop :=
  let p := GodExists name
  StrictlyDominates (accuracy p none) (accuracy p (some false)) ∧
  StrictlyDominates (accuracy p (some true)) (accuracy p (some false)) ∧
  sole p

/-- With both aims, assent improves on suspension. Under error avoidance
alone they tie. -/
def OverSuspension {B : Type} (name : B → Prop) : Prop :=
  let p := GodExists name
  StrictlyDominates (accuracy p (some true)) (accuracy p none) ∧
  (accuracy p (some true) false ↔ accuracy p none false)

/-- Test the difference between the negative test and a witnessed
improvement, including the cost of passing from one to the other on
every member of the earlier two-candidate family. -/
def Boundary : Prop :=
  (∀ p : Prop, (sole p ↔ ¬¬p) ∧
    (StrictlyDominates (accuracy p (some true)) (accuracy p none) ↔ p) ∧
    ¬ StrictlyDominates (accuracy p (some true) false) (accuracy p none false)) ∧
  ((∀ P : Prop, sole (GodExists (Test.described P)) → OverSuspension (Test.described P)) ↔
    TruthCore.Logic.ExcludedMiddle)

/-- Only affirmative and negative contents enter the belief comparison.
Their truth conditions are checked separately from their intended readings.
An assignment of the intended meanings to the two images is still needed. -/
def BeliefComparison {B : Type} (name : B → Prop) (f : Frame) : Prop :=
  ∀ (I R : Type) [Preorder R] (a : f.Agent) (content : Bool ↪ f.Content)
    (against : Bool ↪ f.Consideration) (rank : I → (Bool → Prop) → R),
    (f.Holds (content true) ↔ GodExists name) →
    (f.Holds (content false) ↔ Denial name) →
    Survey f a content against Set.univ (fun b => accuracy (GodExists name) (some b)) rank →
    ForBelief f a content against true false ∧ f.Reason a (content true) ∧
    ¬ ForBelief f a content against false true ∧
    ¬¬ f.Holds (content true) ∧ ¬ f.Holds (content false)

end TruthCore.Causality.RootAccuracy
