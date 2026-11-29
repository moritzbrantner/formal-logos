module

public import TruthCore.Causality.SuppliedInference
public import TruthCore.Results.Causality.IntentionalExemplarExtension.Solution

@[expose] public section

namespace TruthCore.Results.Causality.SuppliedInference

open TruthCore.Causality.SuppliedInference
open TruthCore.Causality.ExerciseContribution (Step Realized Credit)

theorem protocol : ProtocolCertificate := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro i q truth accepted atomTrue conditionalTrue
    have generated : recommendation i = some q := of_decide_eq_true accepted
    exact TruthCore.Logic.MatchedRecommendation.truthPreserved
      truth generated atomTrue conditionalTrue
  · intro i q override
    cases override <;> rfl
  · intro i q
    exact ⟨Bool.false_ne_true, rfl⟩

open Control Control.Event

private theorem stepIff (bypass : Bool) (u v : Event) :
    Step (process bypass) u v ↔
      v ≠ supply ∧ u ∈ (groups bypass).contributors v := by
  constructor
  · rintro ⟨_, _, group, admitted, rfl, input⟩
    exact ⟨admitted.1, input⟩
  · rintro ⟨admitted, input⟩
    exact ⟨rfl, rfl, v, ⟨admitted, admitted⟩, rfl, input⟩

/-- Every recipient event in this process has an actual productive path
from supply, including the constitution event itself. -/
private theorem suppliedPath (bypass : Bool) (e : Event) (recipient : e ≠ supply) :
    Relation.TransGen (Step (process bypass)) supply e := by
  have toPremises : Step (process bypass) supply premises :=
    (stepIff _ _ _).2 ⟨by decide, rfl⟩
  have toComparison : Step (process bypass) premises comparison :=
    (stepIff _ _ _).2 ⟨by decide, rfl⟩
  cases e with
  | supply => exact False.elim (recipient rfl)
  | constitution => exact .single ((stepIff _ _ _).2 ⟨by decide, rfl⟩)
  | premises => exact .single toPremises
  | comparison => exact (Relation.TransGen.single toPremises).tail toComparison
  | conclusion =>
    cases bypass
    · exact ((Relation.TransGen.single toPremises).tail toComparison).tail
        ((stepIff _ _ _).2 ⟨by decide, rfl⟩)
    · exact (Relation.TransGen.single toPremises).tail
        ((stepIff _ _ _).2 ⟨by decide, rfl⟩)

private theorem noBypassComparisonStep (e : Event) :
    ¬ Step (process true) comparison e := by
  intro edge
  have input := (stepIff true comparison e).1 edge
  change e ≠ supply ∧ (groups true).contributors e comparison at input
  cases e <;> simp [groups] at input

private theorem noBypassComparisonPath {e : Event}
    (path : Relation.TransGen (Step (process true)) comparison e) : False := by
  induction path with
  | single edge => exact noBypassComparisonStep _ edge
  | tail _ _ previous => exact previous

theorem constitution : Control.ConstitutionCertificate := by
  have inherited := TruthCore.Results.Causality.IntentionalExemplarExtension.controls
  refine ⟨?_, inherited.2.1, inherited.2.2.1, inherited.2.2.2.1⟩
  intro bypass
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨trivial, fun _ exercised => ⟨exercised, fun _ _ => rfl, rfl⟩⟩
  · refine ⟨Or.inr rfl, ?_⟩
    intro e _
    by_cases isSupply : e = supply
    · subst e
      exact Or.inl rfl
    · have recipient : bearer e = false := by
        cases e <;> simp_all [bearer]
      refine Or.inr ⟨Or.inr rfl, ?_, supply, rfl, suppliedPath bypass e isSupply⟩
      simpa only [process, recipient] using inherited.2.2.2.2.2.2.1
  · intro onlySource
    have admitted : conclusion ≠ supply := by decide
    have sourceInput := onlySource conclusion ⟨admitted, admitted⟩ rfl
      (if bypass then premises else comparison) rfl
    cases bypass <;> cases sourceInput
  · exact ⟨Or.inr rfl, rfl⟩
  · change ¬ (groups bypass).contributors conclusion Event.constitution
    cases bypass <;> simp [groups]
  · exact ⟨comparison, rfl, rfl, rfl⟩
  · rintro ⟨e, _, sourceBearer, processing⟩
    cases e <;> simp_all [process, bearer, respect]
  · exact ⟨supply, comparison, rfl, rfl, rfl, suppliedPath bypass comparison (by decide)⟩
  · cases bypass
    · exact ⟨fun _ => rfl, fun _ => .single ((stepIff _ _ _).2 ⟨by decide, rfl⟩)⟩
    · exact ⟨fun path => False.elim (noBypassComparisonPath path), by intro h; cases h⟩

end TruthCore.Results.Causality.SuppliedInference
