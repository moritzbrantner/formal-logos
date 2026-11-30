module

public import TruthCore.Logic.CorrectionCriterion

/-!
# Which content a failed interaction shows to be in error

Analyst reconstruction, attribution deferred, of the distinction drawn in
`docs/notes/interactivist-apprehension.md` (error access): a failed grasp can
falsify the anticipation that the whole interaction will succeed while an
earlier perception of the glass was correct, because an intervening event
interrupted the grasp.

One reaching episode is reduced to two stipulated Boolean facts: whether the
earlier perception was correct and whether an intervening event interrupted
the grasp. The existing exact data-relative criterion
(`CorrectionCriterion.AdmitsCriterion`) then asks which correctness conditions
the available data classify exactly. Correctness is supplied, not derived;
nothing here is a cognitive subject, an organism, an account of
apprehension or a model of neural error detection. The encoding can fail: if
the perception's correctness were fixed by the outcome, the second clause of
`ErrorLocusControls` would be false.
-/

@[expose] public section

namespace TruthCore.Causality.InteractiveErrorLocus

open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

/-- One reaching episode: whether the earlier perception of the glass was
correct, and whether an intervening event interrupted the grasp. -/
structure Episode where
  perceptionCorrect : Bool
  interrupted : Bool

/-- The grasp succeeds exactly when the earlier perception was correct and
nothing interrupted it. -/
def outcome (e : Episode) : Bool :=
  e.perceptionCorrect && !e.interrupted

/-- The prospective content: this interaction will succeed. -/
def AnticipationCorrect (e : Episode) : Prop :=
  outcome e = true

/-- The earlier perceptual content was correct. -/
def PerceptionCorrect (e : Episode) : Prop :=
  e.perceptionCorrect = true

/-- The outcome together with a signal that an interruption occurred. -/
def outcomeAndInterruption (e : Episode) : Bool × Bool :=
  (outcome e, e.interrupted)

/-- Episodes in which nothing interrupted the grasp. -/
def Uninterrupted : Type :=
  {e : Episode // e.interrupted = false}

/-- The outcome alone exactly classifies the prospective anticipation but not
the earlier perception. Adding the interruption signal does not restore exact
classification over all episodes: an interrupted episode fails whether or not
the perception was correct. Restricted to uninterrupted episodes, the outcome
alone exactly classifies the earlier perception. -/
def ErrorLocusControls : Prop :=
  AdmitsCriterion outcome AnticipationCorrect ∧
    ¬ AdmitsCriterion outcome PerceptionCorrect ∧
    ¬ AdmitsCriterion outcomeAndInterruption PerceptionCorrect ∧
    AdmitsCriterion (fun e : Uninterrupted => outcome e.val)
      (fun e : Uninterrupted => PerceptionCorrect e.val)

end TruthCore.Causality.InteractiveErrorLocus
