module
public import TruthCore.Greek.Aristotle.Physics.BookVII.Chapter2
@[expose] public section
namespace TruthCore.Greek.Aristotle.Physics.ExternalModesAudit
open TruthCore.Greek.Aristotle.Physics

/-- Corrected logical shape for one externally moved locomotion case (243a15-18).
Inclusive alternatives, without exclusivity or a claim that every kind is realized.
The predicates remain opaque: this is not a typed physical-motion definition. -/
def SomeExternalMode
    (MovedByOther Pulling Pushing Carrying Twirling : Prop) : Prop :=
  MovedByOther → (Pulling ∨ Pushing ∨ Carrying ∨ Twirling)

/-- Analyst decomposition of the contact step into four cases, including the
reductions of carrying/twirling (243b13-244b2). These implications are OPEN;
the reduction and physical contact mechanisms are not formalized here. -/
def EachModeHasNoIntermediate
    (Pulling Pushing Carrying Twirling NothingBetween : Prop) : Prop :=
  (Pulling → NothingBetween) ∧ (Pushing → NothingBetween) ∧
    (Carrying → NothingBetween) ∧ (Twirling → NothingBetween)

/-- Exact one-mode propositional assignments, not empirical motion models.
First: pulling alone satisfies classification, refutes the legacy conjunction,
and satisfies the old conjunction-to-contact bridge with contact false. Thus
changing classification alone does not repair the legacy consumer. Second: the
same sole mode with contact true satisfies the per-mode bridge too. -/
def Controls : Prop :=
  SomeExternalMode True True False False False ∧
  (¬ ExternalLocomotionHasFourModesReading True True False False False) ∧
  ExternalLocomotionModesEntailNoIntermediateReading True False False False False ∧
  (¬ EachModeHasNoIntermediate True False False False False) ∧
  (SomeExternalMode True True False False False ∧
    EachModeHasNoIntermediate True False False False True)
end TruthCore.Greek.Aristotle.Physics.ExternalModesAudit
