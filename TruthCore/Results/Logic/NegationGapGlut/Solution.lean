module

public import TruthCore.Logic.NegationGapGlut

@[expose] public section

namespace TruthCore.Results.Logic.NegationGapGlut
open TruthCore.Logic.TruthPilot
open TruthCore.Logic.TruthNontriviality
open TruthCore.Logic.NegationGapGlut

/-- Three contents: a content `t`, its negation `f`, and a content `g` that is
its own negation. -/
inductive Three where
  | t
  | f
  | g

/-- Expressed negation swaps `t` and `f` and fixes `g`. -/
def Three.neg : Three → Three
  | .t => .f
  | .f => .t
  | .g => .g

/-- Exclusion excludes the glut rival; exhaustiveness excludes the gap rival. -/
theorem bridgesExclude (Content : Type) (N : ExpressedNegation Content) :
    (NegationRespected N.truth N.neg → ¬ SomeContentAndNegationHold N) ∧
      (NegationExhaustive N.truth N.neg → ¬ SomeContentAndNegationFail N) := by
  refine ⟨?_, ?_⟩
  · intro hResp ⟨p, hp, hnp⟩
    exact hResp p hnp hp
  · intro hExh ⟨p, hp, hnp⟩
    cases hExh p with
    | inl h => exact hp h
    | inr h => exact hnp h

/-- Glut model: every content except `f` holds; `g` and its negation hold. -/
theorem glutModel :
    ∃ (Content : Type) (N : ExpressedNegation Content),
      SomeContentAndNegationHold N ∧ NegationExhaustive N.truth N.neg ∧
        ¬ NegationRespected N.truth N.neg ∧ ∃ q, ¬ N.truth q := by
  refine ⟨Three, ⟨fun c => c ≠ .f, Three.neg⟩, ⟨.g, ?_, ?_⟩, ?_, ?_, ⟨.f, ?_⟩⟩
  · intro h; cases h
  · intro h; cases h
  · intro p
    cases p with
    | t => exact Or.inl (fun h => by cases h)
    | f => exact Or.inr (fun h => by cases h)
    | g => exact Or.inl (fun h => by cases h)
  · intro hResp
    exact hResp .g (fun h => by cases h) (fun h => by cases h)
  · intro h; exact h rfl

/-- Gap model: only `t` holds; neither `g` nor its negation holds. -/
theorem gapModel :
    ∃ (Content : Type) (N : ExpressedNegation Content),
      SomeContentAndNegationFail N ∧ NegationRespected N.truth N.neg ∧
        ¬ NegationExhaustive N.truth N.neg ∧ ∃ q, N.truth q := by
  refine ⟨Three, ⟨fun c => c = .t, Three.neg⟩, ⟨.g, ?_, ?_⟩, ?_, ?_, ⟨.t, rfl⟩⟩
  · intro h; cases h
  · intro h; cases h
  · intro p hNeg hp
    cases p with
    | t => cases hNeg
    | f => cases hp
    | g => cases hp
  · intro hExh
    cases hExh .g with
    | inl h => cases h
    | inr h => cases h

/-- With exclusion and exhaustiveness, expressed negation is logical negation
of the predicate. -/
theorem senseBridge (Content : Type) (N : ExpressedNegation Content)
    (hResp : NegationRespected N.truth N.neg) (hExh : NegationExhaustive N.truth N.neg) :
    NegationTransparent N := by
  intro p
  refine ⟨fun hNeg hp => hResp p hNeg hp, fun hNot => ?_⟩
  cases hExh p with
  | inl h => exact absurd h hNot
  | inr h => exact h

/-- A transparent predicate excludes both rivals. -/
theorem transparentExcludes (Content : Type) (N : ExpressedNegation Content)
    (hT : NegationTransparent N) :
    ¬ SomeContentAndNegationHold N ∧ ¬ SomeContentAndNegationFail N := by
  refine ⟨fun ⟨p, hp, hnp⟩ => (hT p).1 hnp hp, fun ⟨p, hp, hnp⟩ => hnp ((hT p).2 hp)⟩

theorem gapGlutControls : GapGlutControls :=
  ⟨bridgesExclude, glutModel, gapModel, senseBridge, transparentExcludes⟩

end TruthCore.Results.Logic.NegationGapGlut
