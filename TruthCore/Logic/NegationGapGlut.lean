module

public import TruthCore.Logic.TruthPilot
public import TruthCore.Logic.TruthNontriviality

@[expose] public section

/-!
Two senses of negation, and the rivals of the logic floor stated in the second
(definitional-refutations audit, attempts `368a365e`, `9de1fa8b` and the one
recording this module).

`TruthCore.Logic.CaseNonContradiction.SomeCasePredicateContradictionTrue` and
`TruthCore.Logic.SomeExcludedMiddleInstanceFails` state their rivals with Lean's
logical negation (NEGATION_1, `LogicalNegation`), under which each is refuted
from no premises. This module states them in another sense, in which they are
not refuted by definition: an involutive negation of contents read against a
predicate on contents (NEGATION_2, `ExpressedNegation`), which need not exclude
(the glut, or dialetheic, thesis) and need not be exhaustive (the
truth-value-gap thesis, the denial of bivalence for the predicate; it rivals
excluded middle only for a predicate under which a true disjunction has a true
disjunct). Attribution deferred: analyst formulations.

The two senses are distinct declarations, so a statement in one sense is not a
statement in the other. `GapGlutControls` gives the exact passage between them
(part 4): exclusion and exhaustiveness together make the expressed negation of
a content hold exactly when the content fails. F1 and excluded middle, as
formalized, concern NEGATION_1 and are jointly satisfiable with both rivals; the dispute
sits at the bridges `TruthPilot.NegationRespected` (exclusion) and
`TruthNontriviality.NegationExhaustive` (exhaustiveness).
-/

namespace TruthCore.Logic.NegationGapGlut

open TruthCore.Logic.TruthPilot
open TruthCore.Logic.TruthNontriviality

/-- NEGATION_1, logical negation: Lean's `¬ p`, that is `p → False`, for a Lean
proposition `p`. Named so that the sense has its own declaration; statements
written with `¬` use this sense. It excludes by its type (`p` and `¬ p` never
both hold); exhaustiveness (`p ∨ ¬ p`) is excluded middle. -/
def LogicalNegation (p : Prop) : Prop := ¬ p

/-- NEGATION_2, expressed negation of a content predicate: a type of contents,
a predicate `truth` on them and a map `neg` taking a content to its expressed
negation, which is involutive (`neg_neg`). Neither exclusion
(`NegationRespected truth neg`) nor exhaustiveness
(`NegationExhaustive truth neg`) is part of the sense; each is a separate
bridge. Involution is the only law placed on `neg`; De Morgan laws need
conjunction and disjunction on contents, which this sense lacks, so which
further laws make `neg` a negation stays open. -/
structure ExpressedNegation (Content : Type) where
  truth : Content → Prop
  neg : Content → Content
  neg_neg : ∀ p, neg (neg p) = p

/-- The rival to non-contradiction in NEGATION_2: some content and its expressed negation both
satisfy the predicate. -/
def SomeContentAndNegationHold {Content : Type} (N : ExpressedNegation Content) : Prop :=
  ∃ p, N.truth p ∧ N.truth (N.neg p)

/-- The gap thesis in NEGATION_2: some content such that neither it nor its
expressed negation satisfies the predicate. -/
def SomeContentAndNegationFail {Content : Type} (N : ExpressedNegation Content) : Prop :=
  ∃ p, ¬ N.truth p ∧ ¬ N.truth (N.neg p)

/-- Transparency of the predicate for expressed negation with NEGATION_1: the
expressed negation of a content holds exactly when the content fails, where
"fails" is Lean's explosive negation. With such a predicate a gap in a content
gives `¬ truth p ∧ ¬ ¬ truth p`, and a glut gives `truth p ∧ ¬ truth p`. This is
not transparency in a theory's own logic: a naive truth predicate in a
paraconsistent logic is transparent there without being transparent in this
sense. -/
def NegationTransparent {Content : Type} (N : ExpressedNegation Content) : Prop :=
  ∀ p, N.truth (N.neg p) ↔ LogicalNegation (N.truth p)

/-- The controls.
(1) For every expressed negation, exclusion excludes the glut rival and
exhaustiveness excludes the gap rival.
(2) A glut model: the glut rival holds with exhaustive negation that does not
exclude, and some content fails, so the predicate is not trivial.
(3) A gap model: the gap rival holds with exclusive negation that is not
exhaustive, and some content holds, so the predicate is not empty.
(4) The bridge between the senses: with exclusion and exhaustiveness, the
predicate is transparent for expressed negation (`NegationTransparent`).
(5) A predicate transparent with NEGATION_1 excludes both rivals, so the
models of (2) and (3) are not transparent in that sense.
Consistency and consequence of these encodings only; no defense of either
rival. -/
def GapGlutControls : Prop :=
  (∀ (Content : Type) (N : ExpressedNegation Content),
      (NegationRespected N.truth N.neg → ¬ SomeContentAndNegationHold N) ∧
      (NegationExhaustive N.truth N.neg → ¬ SomeContentAndNegationFail N)) ∧
  (∃ (Content : Type) (N : ExpressedNegation Content),
      SomeContentAndNegationHold N ∧ NegationExhaustive N.truth N.neg ∧
        ¬ NegationRespected N.truth N.neg ∧ ∃ q, ¬ N.truth q) ∧
  (∃ (Content : Type) (N : ExpressedNegation Content),
      SomeContentAndNegationFail N ∧ NegationRespected N.truth N.neg ∧
        ¬ NegationExhaustive N.truth N.neg ∧ ∃ q, N.truth q) ∧
  (∀ (Content : Type) (N : ExpressedNegation Content),
      NegationRespected N.truth N.neg → NegationExhaustive N.truth N.neg →
        NegationTransparent N) ∧
  (∀ (Content : Type) (N : ExpressedNegation Content),
      NegationTransparent N →
        ¬ SomeContentAndNegationHold N ∧ ¬ SomeContentAndNegationFail N)

end TruthCore.Logic.NegationGapGlut
