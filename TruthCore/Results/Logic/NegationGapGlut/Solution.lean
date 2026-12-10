module

public import TruthCore.Logic.NegationGapGlut

@[expose] public section

namespace TruthCore.Results.Logic.NegationGapGlut
open TruthCore.Logic.TruthPilot
open TruthCore.Logic.TruthNontriviality
open TruthCore.Logic.NegationGapGlut

/-- Four contents in two pairs: `t` and its negation `f`, and `l` and its
negation `nl`. No content is its own negation. -/
inductive Four where
  | t
  | f
  | l
  | nl

/-- Expressed negation swaps `t` with `f` and `l` with `nl`. -/
def Four.neg : Four → Four
  | .t => .f
  | .f => .t
  | .l => .nl
  | .nl => .l

theorem Four.neg_neg (p : Four) : p.neg.neg = p := by
  cases p <;> rfl

/-- The expressed negation of `Four` with a given predicate. -/
def Four.expressed (truth : Four → Prop) : ExpressedNegation Four :=
  ⟨truth, Four.neg, Four.neg_neg⟩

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

/-- Glut model: every content except `f` holds; `l` and its negation hold. -/
theorem glutModel :
    ∃ (Content : Type) (N : ExpressedNegation Content),
      SomeContentAndNegationHold N ∧ NegationExhaustive N.truth N.neg ∧
        ¬ NegationRespected N.truth N.neg ∧ ∃ q, ¬ N.truth q := by
  refine ⟨Four, Four.expressed (fun c => c ≠ .f), ⟨.l, ?_, ?_⟩, ?_, ?_, ⟨.f, ?_⟩⟩
  · intro h; cases h
  · intro h; cases h
  · intro p
    cases p with
    | t => exact Or.inl (fun h => by cases h)
    | f => exact Or.inr (fun h => by cases h)
    | l => exact Or.inl (fun h => by cases h)
    | nl => exact Or.inl (fun h => by cases h)
  · intro hResp
    exact hResp .l (fun h => by cases h) (fun h => by cases h)
  · intro h; exact h rfl

/-- Gap model: only `t` holds; neither `l` nor its negation holds. -/
theorem gapModel :
    ∃ (Content : Type) (N : ExpressedNegation Content),
      SomeContentAndNegationFail N ∧ NegationRespected N.truth N.neg ∧
        ¬ NegationExhaustive N.truth N.neg ∧ ∃ q, N.truth q := by
  refine ⟨Four, Four.expressed (fun c => c = .t), ⟨.l, ?_, ?_⟩, ?_, ?_, ⟨.t, rfl⟩⟩
  · intro h; cases h
  · intro h; cases h
  · intro p hNeg hp
    cases p with
    | t => cases hNeg
    | f => cases hp
    | l => cases hp
    | nl => cases hp
  · intro hExh
    cases hExh .l with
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
