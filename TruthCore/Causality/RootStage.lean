module

public import TruthCore.Results.Causality.RootJudgment.Solution
public import TruthCore.Comparison.ExcludedMiddle
public import TruthCore.Logic.Doxastic

/-! A diagnostic for a particular encoding of proof markers, and
a test of selective withholding with the same two candidates. -/
@[expose] public section

namespace TruthCore.Causality.RootStage
open TruthCore.Case.Catholicism
open TruthCore.Causality.RootJudgment.Test
open TruthCore.Logic.Doxastic
open TruthCore.English.Iemhoff

/-- At the undecided stage, no content carries a proof marker. In
particular, the earlier witness to an undecided stage cannot be read as
selective ignorance at an otherwise populated stage. -/
def MarkerBoundary : Prop :=
  ∀ (Stage : Type) (proved : Stage → Prop → Prop),
    (SomePropositionUndecidedReading proved ↔ ∃ st, ∀ q, ¬ proved st q) ∧
    ∀ st p, ¬ proved st p → ¬ proved st (¬ p) → ∀ q, ¬ proved st q

/-- Keep both resolutions live, with no change of candidate identity.
This is a belief frame, not an interpretation of the proof markers. -/
def alternatives : Context Unit Bool :=
  ⟨fun _ => fixed (fun _ => True), true⟩

/-- The state of the second candidate is unresolved. The existential
claim holds across both resolutions, but neither fixed individual is
recognized as a bearer and neither is ruled out. -/
def Selective : Prop :=
  let c := alternatives
  Believes c () (fun b => GodExists (described (b = true))) c.actual ∧
  Withholds c () (fun b => b = true) c.actual ∧
  ∀ x, Withholds c () (fun b => described (b = true) x) c.actual

end TruthCore.Causality.RootStage
