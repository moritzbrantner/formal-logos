module

public import TruthCore.Causality.ConcurrentActualization

/-!
# Four profiles of a source and an effect over a history (#462, Model 4)

Analyst formulation for #462 (Model 4), attribution deferred: no claim states
any definition below, and no profile is attributed to a theologian or
philosopher.

The world-level relation `Ontic.Causes w c x` of the #462 modal models
(`NecessaryVariableEffects`, `SelectedEffectBridge`) has no time index. It does
not say whether `c` gives `x` being without a presupposed subject, produces
`x`'s coming to be out of a presupposed subject, keeps giving `x` being while
`x` is present, or is merely present together with `x`
(`docs/notes/selected-effect-bridge-462.md`, "Philosophical scope"). This module
types the four profiles over the existing temporal `History` and the existing
`BeingGiving.GivesAt` primitive (definition 158301bc), and checks how they
relate.

**New primitive.** `PresupposedSubject.OutOf v x m`: in history `v`, `x` is
given being or comes to be *out of* `m`, a subject presupposed to it (bronze for
a statue, wood for a fire). Explicitly identified PRIMITIVE (Encode first); no
axiom constrains it. It is not grounding, not causation, not temporal
precedence and not parthood: nothing says that `m` exists, is present, causes
anything, or is a part of `x`. "Presupposed" is not typed: `OutOf` carries no
temporal order, so it means at most a priority by nature; `ProducesOutOfSubject`
adds presence of the subject at an earlier moment explicitly.

**The four profiles** (none is defined through `Ontic.Causes`):

* `CoPresent h v c x`: `c` and `x` are present at a common moment. No giving
  is required.
* `GivesBeingFromNoSubject h G S v c x`: `c` gives `x` being at some moment at
  which `x` is present, and `x` is out of no presupposed subject in `v`. The
  part of creation ex nihilo that the corpus notes as not encoded in
  `IsCreatorOfAll` (definition 92c03350: "production from no presupposed
  subject"), stated over `GivesAt`, not over `CausesIn`: `IsCreatorOfAll` still
  does not encode it, and no lemma links the two. It does not encode freedom, a beginning, a whole order of
  creatures, or that the giver is God. It does not require a first moment of
  `x`, an empty moment, or anything earlier than `x`.
* `ProducesOutOfSubject h G S v c x`: `c` gives `x` being at a first moment of
  `x`'s presence (so `c` is a CAUSE_OF_BEING_1 originating cause), and `x` is
  out of a subject present at an earlier moment. On the STRICT esse-giving
  reading of `GivesAt` this is esse-giving at onset from a prior subject; on the
  INCLUSIVE reading it also covers causing coming to be, as a parent or a
  builder does (`SustainingCausation`, module docstring). Event production in
  #462's sense is read in this second way; no event ontology is added.
* `SustainsBeing h G v c x` (existing, CAUSE_OF_BEING_2): conservation, typed as
  giving being at every moment of `x`'s presence.

**One reading per model.** In any one model `G` is one relation, so the
profiles are compared under one reading of `GivesAt`. On the strict reading,
`ProducesOutOfSubject` is esse-giving at a first moment out of an earlier
subject, not a builder's production; on the inclusive reading,
`GivesBeingFromNoSubject` also counts causing coming to be from no subject. The
profiles are not exhaustive: an effect out of a subject present only together
with it, or an everlasting effect out of an everlasting subject, falls under
neither `GivesBeingFromNoSubject` nor `ProducesOutOfSubject`.

**What the controls show.** Ex nihilo giving and production out of a subject
exclude each other for one effect in one history; under the contact principle
each giving profile yields co-presence, and co-presence yields none of them.
Conservation of an effect that is out of no subject is ex nihilo giving.
Giving from no subject neither entails conservation nor is entailed by it (the
latter direction needs a nonempty `OutOf`), and it needs no first moment. Every
control shares one world-level ontology, `ontic`, with a necessary source, a
contingent effect and a sound causal edge. Over it the three giving profiles
vary, so the world-level facts do not settle them. Co-presence does not vary:
in a history coherent at its present moment (`CoherentAtNow`, as both control
histories are) a sound `Causes` edge already yields it, so mere co-occurrence
is the floor the world-level facts give. The candidate bridge
`NoSubjectGivingPersists` makes the subject relation do work: with it, a cause
of another's being that originates it out of no subject sustains it, which
yields the weak sustaining reading ce55210c; without it, or for an effect out
of a subject, that reading can fail.

Applicability of every definition to reality remains OPEN.
-/

@[expose] public section

namespace TruthCore.Causality.ProductionModes

open TruthCore.Modal.TemporalHistory
open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Modal.NecessaryContingentActivity
open TruthCore.Causality.SustainingCausation
open TruthCore.Causality.ConcurrentActualization

/-- Explicitly identified PRIMITIVE relation (Encode first).

* `OutOf v x m`: in history `v`, `x` is given being or comes to be out of `m`, a
  subject presupposed to it.

No axiom constrains it. -/
structure PresupposedSubject (W B : Type) where
  OutOf : W → B → B → Prop

/-- `c` and `x` are present at a common moment of history `v`. -/
def CoPresent {W B T : Type} (h : History W B T) (v : W) (c x : B) : Prop :=
  ∃ t, h.IsAt v c t ∧ h.IsAt v x t

/-- `c` gives `x` being at some moment of `x`'s presence in history `v`, and `x`
is out of no presupposed subject in `v`. -/
def GivesBeingFromNoSubject {W B T : Type} (h : History W B T) (G : BeingGiving W B T)
    (S : PresupposedSubject W B) (v : W) (c x : B) : Prop :=
  (∃ t, h.IsAt v x t ∧ G.GivesAt v c x t) ∧ ∀ m, ¬ S.OutOf v x m

/-- `c` gives `x` being at a first moment `b` of `x`'s presence in history `v`,
and `x` is out of a subject `m` present at a moment strictly before `b`. -/
def ProducesOutOfSubject {W B T : Type} [Preorder T] (h : History W B T)
    (G : BeingGiving W B T) (S : PresupposedSubject W B) (v : W) (c x : B) : Prop :=
  ∃ m b, S.OutOf v x m ∧ BeginsAt h v x b ∧ G.GivesAt v c x b ∧
    ∃ s, s < b ∧ h.IsAt v m s

/-- Giving persists for what is out of no subject: in every history, whatever
gives a thing that is out of no presupposed subject being at a first moment of
its presence (CAUSE_OF_BEING_1) gives it being at every moment of its presence
(CAUSE_OF_BEING_2). A candidate bridge from "out of no subject" to conservation,
used here only in the controls; nothing asserts it. -/
def NoSubjectGivingPersists {W B T : Type} [Preorder T] (h : History W B T)
    (G : BeingGiving W B T) (S : PresupposedSubject W B) : Prop :=
  ∀ v c x, OriginatesBeing h G v c x → (∀ m, ¬ S.OutOf v x m) → SustainsBeing h G v c x

namespace Control

/-- Three rigid individuals: the source, the effect, and a candidate subject. -/
inductive Item where
  | source
  | effect
  | subject
  deriving DecidableEq

/-- Two mutually accessible worlds. -/
def frame : TruthCore.Modal.Frame Bool := ⟨fun _ _ => True⟩

/-- The world-level ontology shared by every control: the source exists at both
worlds, the effect and the subject only at world `true`, and the only causal
edge is source to effect at world `true`. -/
def ontic : Ontic Bool Item where
  frame := frame
  ExistsAt := fun v x => x = .source ∨ (v = true ∧ (x = .effect ∨ x = .subject))
  Causes := fun v c x => v = true ∧ c = .source ∧ x = .effect

/-- The effect begins at time `1`: the source is present at every time of both
worlds; at world `true` the subject is present at every time and the effect at
every time from `1` on. -/
def begun : History Bool Item Int where
  ontic := ontic
  IsAt := fun v x t => x = .source ∨ (v = true ∧ (x = .subject ∨ (x = .effect ∧ 1 ≤ t)))
  now := 1

/-- The effect is present at every time of world `true` and has no first moment. -/
def everlasting : History Bool Item Int where
  ontic := ontic
  IsAt := fun v x _ => x = .source ∨ (v = true ∧ (x = .subject ∨ x = .effect))
  now := 1

/-- No giving. -/
def noGiving : BeingGiving Bool Item Int := ⟨fun _ _ _ _ => False⟩

/-- The source gives the effect being at time `1` only, at world `true`. -/
def onsetGiving : BeingGiving Bool Item Int :=
  ⟨fun v c x t => v = true ∧ c = .source ∧ x = .effect ∧ t = 1⟩

/-- The source gives the effect being at every time from `1` on, at world `true`. -/
def fromOnsetGiving : BeingGiving Bool Item Int :=
  ⟨fun v c x t => v = true ∧ c = .source ∧ x = .effect ∧ 1 ≤ t⟩

/-- The source gives the effect being at every time, at world `true`. -/
def alwaysGiving : BeingGiving Bool Item Int :=
  ⟨fun v c x _ => v = true ∧ c = .source ∧ x = .effect⟩

/-- Nothing is out of a presupposed subject. -/
def noSubject : PresupposedSubject Bool Item := ⟨fun _ _ _ => False⟩

/-- At world `true` the effect is out of the subject. -/
def outOfSubject : PresupposedSubject Bool Item :=
  ⟨fun v x m => v = true ∧ x = .effect ∧ m = .subject⟩

/-- The source causes the effect's being (the tenseless `CausesIn`, one respect). -/
def sourceCausesEffect : Item → Item → Unit → Prop :=
  fun c x _ => c = .source ∧ x = .effect

/-- Relations among the four profiles and finite controls.

(1) For all types, histories, givings, subject relations, worlds and
individuals: (a) ex nihilo giving to `x` excludes production of `x` out of a
subject by any `c'`; (b) production out of a subject is CAUSE_OF_BEING_1
origination; (c) conservation of an `x` out of no subject is ex nihilo
giving; (d) under the contact principle (`GiverPresentWhenGiving`) each of ex
nihilo giving, production out of a subject and conservation yields
co-presence; (e) in a history coherent at its present moment (`CoherentAtNow`)
with sound distinct causal relata, the two relata of any `Causes` edge are
co-present; (f) if giving persists for what is out of no subject
(`NoSubjectGivingPersists`) and every cause of another's being that is present
at some moment originates it and it is out of no subject, the weak sustaining
reading (`CausingAnothersBeingIsSustaining`, statement ce55210c) holds.

(2) The shared ontology `ontic` (used by `begun` and `everlasting`): sound
distinct causal relata, the source necessary at `true`, the effect contingent at
`true`, the source causes the effect at `true`; both histories are coherent at
their present moment.

(3) `begun` with no giving and no subject: source and effect are co-present at
`true`, the contact principle holds, and the source neither gives the effect
being from no subject, nor produces it out of a subject, nor originates it, nor
conserves it.

(4) `begun` with giving at onset only and the effect out of the subject: the
source produces the effect out of the subject; it does not give it being from no
subject and does not conserve it; `NoSubjectGivingPersists` holds (vacuously for
this effect) and the weak sustaining reading fails for `sourceCausesEffect`.

(5) `begun` with giving at onset only and no subject: the source gives the
effect being from no subject and originates it, the contact principle holds, and
the source neither conserves the effect nor produces it out of a subject;
`NoSubjectGivingPersists` fails, and the weak sustaining reading fails for
`sourceCausesEffect`.

(6) `begun` with giving at every moment from onset and the effect out of the
subject: the source conserves the effect and produces it out of the subject, and
does not give it being from no subject.

(7) `everlasting` with giving at every moment and no subject: the source
conserves the effect and gives it being from no subject, the effect has no first
moment at `true` (so the source does not originate it), the contact principle
holds, and the weak sustaining reading holds for `sourceCausesEffect`.

(8) `begun` with giving at every moment from onset and no subject:
`NoSubjectGivingPersists` holds, the source gives the effect being from no
subject, originates and conserves it, and the weak sustaining reading holds for
`sourceCausesEffect`. -/
def Certificate : Prop :=
  (∀ (W B T : Type) [Preorder T] (h : History W B T) (G : BeingGiving W B T)
      (S : PresupposedSubject W B) (v : W) (c c' x : B),
      GivesBeingFromNoSubject h G S v c x → ¬ ProducesOutOfSubject h G S v c' x) ∧
  (∀ (W B T : Type) [Preorder T] (h : History W B T) (G : BeingGiving W B T)
      (S : PresupposedSubject W B) (v : W) (c x : B),
      ProducesOutOfSubject h G S v c x → OriginatesBeing h G v c x) ∧
  (∀ (W B T : Type) (h : History W B T) (G : BeingGiving W B T)
      (S : PresupposedSubject W B) (v : W) (c x : B),
      SustainsBeing h G v c x → (∀ m, ¬ S.OutOf v x m) →
        GivesBeingFromNoSubject h G S v c x) ∧
  (∀ (W B T : Type) [Preorder T] (h : History W B T) (G : BeingGiving W B T)
      (S : PresupposedSubject W B) (v : W) (c x : B),
      GiverPresentWhenGiving h G →
        (GivesBeingFromNoSubject h G S v c x → CoPresent h v c x) ∧
        (ProducesOutOfSubject h G S v c x → CoPresent h v c x) ∧
        (SustainsBeing h G v c x → CoPresent h v c x)) ∧
  (∀ (W B T : Type) (h : History W B T) (w : W) (c x : B),
      SoundDistinctCauses h.ontic → CoherentAtNow h → h.ontic.Causes w c x →
        CoPresent h w c x) ∧
  (∀ (W B T Respect : Type) [Preorder T] (h : History W B T) (G : BeingGiving W B T)
      (S : PresupposedSubject W B) (CausesIn : B → B → Respect → Prop) (esse : Respect),
      NoSubjectGivingPersists h G S →
      (∀ v c x, c ≠ x → CausesIn c x esse → (∃ t, h.IsAt v x t) →
        OriginatesBeing h G v c x ∧ ∀ m, ¬ S.OutOf v x m) →
      CausingAnothersBeingIsSustaining h G CausesIn esse) ∧
  (SoundDistinctCauses ontic ∧ NecessaryAt ontic true .source ∧
    ContingentAt ontic true .effect ∧ ontic.Causes true .source .effect ∧
    CoherentAtNow begun ∧ CoherentAtNow everlasting) ∧
  (CoPresent begun true .source .effect ∧ GiverPresentWhenGiving begun noGiving ∧
    ¬ GivesBeingFromNoSubject begun noGiving noSubject true .source .effect ∧
    ¬ ProducesOutOfSubject begun noGiving noSubject true .source .effect ∧
    ¬ OriginatesBeing begun noGiving true .source .effect ∧
    ¬ SustainsBeing begun noGiving true .source .effect) ∧
  (ProducesOutOfSubject begun onsetGiving outOfSubject true .source .effect ∧
    ¬ GivesBeingFromNoSubject begun onsetGiving outOfSubject true .source .effect ∧
    ¬ SustainsBeing begun onsetGiving true .source .effect ∧
    NoSubjectGivingPersists begun onsetGiving outOfSubject ∧
    ¬ CausingAnothersBeingIsSustaining begun onsetGiving sourceCausesEffect ()) ∧
  (GivesBeingFromNoSubject begun onsetGiving noSubject true .source .effect ∧
    OriginatesBeing begun onsetGiving true .source .effect ∧
    GiverPresentWhenGiving begun onsetGiving ∧
    ¬ SustainsBeing begun onsetGiving true .source .effect ∧
    ¬ ProducesOutOfSubject begun onsetGiving noSubject true .source .effect ∧
    ¬ NoSubjectGivingPersists begun onsetGiving noSubject ∧
    ¬ CausingAnothersBeingIsSustaining begun onsetGiving sourceCausesEffect ()) ∧
  (SustainsBeing begun fromOnsetGiving true .source .effect ∧
    ProducesOutOfSubject begun fromOnsetGiving outOfSubject true .source .effect ∧
    ¬ GivesBeingFromNoSubject begun fromOnsetGiving outOfSubject true .source .effect) ∧
  (SustainsBeing everlasting alwaysGiving true .source .effect ∧
    GivesBeingFromNoSubject everlasting alwaysGiving noSubject true .source .effect ∧
    (¬ ∃ b, BeginsAt everlasting true .effect b) ∧
    ¬ OriginatesBeing everlasting alwaysGiving true .source .effect ∧
    GiverPresentWhenGiving everlasting alwaysGiving ∧
    CausingAnothersBeingIsSustaining everlasting alwaysGiving sourceCausesEffect ()) ∧
  (NoSubjectGivingPersists begun fromOnsetGiving noSubject ∧
    GivesBeingFromNoSubject begun fromOnsetGiving noSubject true .source .effect ∧
    OriginatesBeing begun fromOnsetGiving true .source .effect ∧
    SustainsBeing begun fromOnsetGiving true .source .effect ∧
    CausingAnothersBeingIsSustaining begun fromOnsetGiving sourceCausesEffect ())

end Control

end TruthCore.Causality.ProductionModes
