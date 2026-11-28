module

public import TruthCore.Causality.Frame
public import TruthCore.Causality.SustainingCausation
public import TruthCore.Modern.Hume.CauseEffectAsymmetry
public import TruthCore.Modern.Hume.Regularity

/-!
# Hume's cause, typed: relata, priority, contiguity, constant conjunction and felt determination

Issue #1558 (audit #390, section 4, P1; owner decision of 2026-10-26 on #390, item 4).
The I.3.3 test vocabulary (`TruthCore.Modern.Hume.Conceivability.NarrowWithholding`)
carries Hume's "cause" and "beginning" only as opaque parameters (`refutes : D → Prop`
over an uninterpreted description type). This module gives the relation a typed
carrier, so that statements about Hume's cause can fail.

**Carrier.** A `HumeCauseCarrier` takes the causality family's shared frame
(`TruthCore.Causality.Frame.CausalityFrame`, owner decision #1784) as input. Its
relata are the frame's beings, located in the frame's temporal history
(`history.IsAt v x t`, presence of `x` at moment `t` of history `v`). Over the frame
it adds only Hume's own primitives, each unconstrained and unrelated to the others
and to the frame's fields:

* `contiguous v a b`: `a` and `b` are contiguous in history `v`;
* `resembles a a'`: `a'` resembles `a` (the similarity of objects in VII.29);
* `determines a b`: the mind is determined by custom from the idea of `a` to the
  idea of `b` (the "transition of thought" of VII.29's second definition).

**Priority** is not a primitive: `Precedes H v a b` says that `a` begins strictly
before `b` begins (both begin, in `BeginsAt`'s sense, at moments `s < t`).

**The two definitions.** `PhilosophicalCause` is priority, contiguity and constant
conjunction (every object resembling `a` is followed, contiguously, by one
resembling `b`); `NaturalCause` is priority, contiguity and felt determination.
They refine the existing VII.29 readings: `philosophicalCause_regularCause` and
`naturalCause_mentalCause` below show that each implies
`TruthCore.Modern.Hume.Regularity.RegularCause` / `MentalCause` instantiated with
`Precedes` as "followed by". VII.29 (pinned witness HUME-ENQUIRY-VII, claims
HUME-VII-29-FIRST-DEFINITION and -SECOND-DEFINITION) states neither definition with
contiguity. **Contiguity is an analyst component, attribution deferred**: no pinned
witness covers it and no passage was read for it. Treatise I.3.2 and I.3.14 are named
only as the expected places to look (navigation), not as a reading.

**Applicability.** Every primitive is a parameter. Nothing here says that any actual
relation is a Hume cause, that Hume's analysis is correct, or that his relation is
the case's causal relation: `GivesAt` (the case's being-giving) and Hume's
components are independent fields, and no bridge between them is assumed
(DISAMB-HUME-MAXIM-RELATION).
-/

@[expose] public section

namespace TruthCore.Modern.Hume.CauseCarrier

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Modal.TemporalHistory (History BeginsAt)
open TruthCore.Causality.SustainingCausation (BeingGiving OriginatesBeing)
open TruthCore.Modern.Hume.CauseEffectAsymmetry (NoMutualCauseReading)
open TruthCore.Modern.Hume.Regularity (RegularCause MentalCause)

/-- Hume's cause carrier over a causality frame on worlds `W`, beings `B`, moments `T`
and respects `R`. The frame supplies the relata and their temporal history; the three
fields are Hume's own primitives. No field is constrained or related to another. -/
structure HumeCauseCarrier (W B T R : Type) where
  /-- The shared causality frame; Hume's relata are its beings, located in its history. -/
  frame : CausalityFrame W B T R
  /-- `contiguous v a b`: `a` and `b` are contiguous in history `v` (analyst component;
  attribution deferred). -/
  contiguous : W → B → B → Prop
  /-- `resembles a a'`: `a'` is an object similar to `a` (VII.29, first definition). -/
  resembles : B → B → Prop
  /-- `determines a b`: custom determines the mind to pass from the idea of `a` to the
  idea of `b` (VII.29, second definition). A mental transition, not succession. -/
  determines : B → B → Prop

variable {W B T R : Type}

/-- Hume's priority: in history `v`, `a` begins strictly before `b` begins. -/
def Precedes [Preorder T] (H : HumeCauseCarrier W B T R) (v : W) (a b : B) : Prop :=
  ∃ s t, s < t ∧ BeginsAt H.frame.history v a s ∧ BeginsAt H.frame.history v b t

/-- Constant conjunction: every object resembling `a` is followed, with priority and
contiguity, by some object resembling `b`. -/
def ConstantlyConjoined [Preorder T] (H : HumeCauseCarrier W B T R) (v : W) (a b : B) :
    Prop :=
  ∀ a', H.resembles a a' → ∃ b', H.resembles b b' ∧ Precedes H v a' b' ∧ H.contiguous v a' b'

/-- Hume's cause as a philosophical relation: priority, contiguity and constant
conjunction. -/
def PhilosophicalCause [Preorder T] (H : HumeCauseCarrier W B T R) (v : W) (a b : B) :
    Prop :=
  Precedes H v a b ∧ H.contiguous v a b ∧ ConstantlyConjoined H v a b

/-- Hume's cause as a natural relation: priority, contiguity and the felt
determination of the mind from `a` to `b`. -/
def NaturalCause [Preorder T] (H : HumeCauseCarrier W B T R) (v : W) (a b : B) : Prop :=
  Precedes H v a b ∧ H.contiguous v a b ∧ H.determines a b

/-- The case's being-giving read off the carrier's frame (as
`TruthCore.Causality.FrameAdapters.giving` does). -/
def giving (H : HumeCauseCarrier W B T R) : BeingGiving W B T := ⟨H.frame.GivesAt⟩

/-- Treatise I.3.3 §3, typed (separability of the idea of a beginning from the idea of a
cause): for every temporal history and every thing beginning in it, the presence facts
fix neither an originating cause of its being (`OriginatesBeing`, CAUSE_OF_BEING_1, the
case's sense) nor a Hume cause of either definition. There is a carrier on that same
history in which the beginning has no cause in any of the three senses, and, when some
thing begins strictly earlier, another carrier on the same history in which that
earlier thing is a cause of it in all three senses. (`_esse` only supplies the respect
of being that a frame needs.)

This is a statement about the vocabulary, not about the world. It holds by the frame's
design: being-giving (`GivesAt`) and Hume's components are primitives independent of
presence, so any premise relating them to presence is independent of the history in
this sense. It records that "whatever begins has a cause" is not analytic relative to
the history: a model-theoretic analogue of the separability of ideas that I.3.3 §3
claims, not a reconstruction of Hume's conceivability argument. The second carrier's
cause need not satisfy any concreteness predicate, so it does not witness the case
premise that beginnings have a *concrete* originating cause. It does not say that
anything actually begins without a cause. -/
def BeginningSeparableFromCause : Prop :=
  ∀ (W B T R : Type) [Preorder T] (h : History W B T) (_esse : R) (v : W) (x : B) (t : T),
    BeginsAt h v x t →
      (∃ H : HumeCauseCarrier W B T R, H.frame.history = h ∧
        (¬ ∃ c, OriginatesBeing h (giving H) v c x) ∧
        (¬ ∃ a, PhilosophicalCause H v a x) ∧ (¬ ∃ a, NaturalCause H v a x)) ∧
      ((∃ a s, s < t ∧ BeginsAt h v a s) →
        ∃ H : HumeCauseCarrier W B T R, H.frame.history = h ∧ ∃ a,
          OriginatesBeing h (giving H) v a x ∧
          PhilosophicalCause H v a x ∧ NaturalCause H v a x)

/-! ## Reuse of the VII.29 readings -/

/-- The philosophical relation implies VII.29's first definition with `Precedes` as
"followed by" and `resembles` as similarity (contiguity is dropped). -/
theorem philosophicalCause_regularCause [Preorder T] (H : HumeCauseCarrier W B T R)
    (v : W) (a b : B) (hab : PhilosophicalCause H v a b) :
    RegularCause H.resembles (Precedes H v) a b := by
  refine ⟨hab.1, fun a' ha' => ?_⟩
  obtain ⟨b', hb', hprec, _⟩ := hab.2.2 a' ha'
  exact ⟨b', hb', hprec⟩

/-- The natural relation implies VII.29's second definition with `Precedes` as
"followed by" and `determines` as the transition of thought. -/
theorem naturalCause_mentalCause [Preorder T] (H : HumeCauseCarrier W B T R)
    (v : W) (a b : B) (hab : NaturalCause H v a b) :
    MentalCause (Precedes H v) H.determines a b :=
  ⟨hab.1, hab.2.2⟩

/-! ## Priority and Hume's asymmetry maxim -/

/-- On a linear order of moments a thing begins at most once. -/
theorem beginsAt_unique [LinearOrder T] {h : History W B T} {v : W} {x : B} {s t : T}
    (hs : BeginsAt h v x s) (ht : BeginsAt h v x t) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd hs.1 (ht.2 s hlt)
  · exact heq
  · exact absurd ht.1 (hs.2 t hgt)

/-- Priority is asymmetric on a linear order of moments. -/
theorem precedes_asymm [LinearOrder T] (H : HumeCauseCarrier W B T R) (v : W) (a b : B)
    (hab : Precedes H v a b) : ¬ Precedes H v b a := by
  rintro ⟨t', s', hts, hb', ha'⟩
  obtain ⟨s, t, hst, ha, hb⟩ := hab
  have e1 : s = s' := beginsAt_unique ha ha'
  have e2 : t = t' := beginsAt_unique hb hb'
  subst e1; subst e2
  exact lt_asymm hst hts

/-- Treatise I.3.6 §7's maxim holds of Hume's typed philosophical cause on a linear order
of moments: it follows from the priority clause alone. -/
theorem philosophicalCause_noMutual [LinearOrder T] (H : HumeCauseCarrier W B T R)
    (v : W) : NoMutualCauseReading (PhilosophicalCause H v) :=
  fun a b _ hmut => precedes_asymm H v a b hmut.1.1 hmut.2.1

/-- The same for the natural relation. -/
theorem naturalCause_noMutual [LinearOrder T] (H : HumeCauseCarrier W B T R)
    (v : W) : NoMutualCauseReading (NaturalCause H v) :=
  fun a b _ hmut => precedes_asymm H v a b hmut.1.1 hmut.2.1

end TruthCore.Modern.Hume.CauseCarrier
