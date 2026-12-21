module

public import TruthCore.Causality.GroundedBeginnings
public import TruthCore.Explanation.EmptyTruthmaker

/-!
# Empty moment versus empty history: the scope of inert emptiness

Analyst formulation for #436 and premise A2 of Arrival A in the modal spine to
"God exists" (`docs/notes/modal-spine.md`). Attribution deferred; no source is
claimed.

Premise A2, `InertEmptiness.EmptinessStaysEmpty` (statement `395cb0f6`), says
that inside one history a concrete-empty *moment* is followed only by
concrete-empty moments. The question "why is there a world with events rather
than an empty one?" is often run together with it. This module separates three
things that A2 could be taken to be about:

* an **empty moment inside a history** (`InertEmptiness.ConcreteEmptyAt`): no
  concrete thing is present at one time of one history;
* an **empty complete history** (`ConcreteEmptyHistory`): no concrete thing is
  present at any time of the history;
* the **possibility of an empty complete history** (`PossiblyConcreteEmptyHistory`):
  some history accessible from the selected world is wholly concrete-empty.
  Accessibility is the frame's modal relation. A2 compares moments only within
  one history and never mentions the frame, so by its definition it treats
  accessibility as no passage of time or causal transition (the stipulated
  separation of worlds and histories); `Control.initialStateDisjoint`
  illustrates this.

**What A2 says about activity.** A2 is equivalent to its populated-moment version: for
every history and every moment at which something concrete is present
(`PopulatedAt`), no moment strictly before it in that history is
concrete-empty (`NoEmptyMomentBefore`). Applied to the present moment of one
history, A2 gives that this history did not pass from a concrete-empty moment
to the present one. A2 says more than that one instance: it also constrains
later moments and every other history, which Arrival A uses together with A3.
The checked controls show A2 is independent of a possible empty complete
history and, without A3, yields no necessary concrete being
(`InertEmptiness.Control.initialState`).

**Non-concrete items at an empty moment.** `ConcreteEmptyAt` lets non-concrete
items be present at a concrete-empty moment. If such an item may count as the
ground of a later concrete beginning (`BeginningsHaveLastingGroundOfAnyKind`),
the grounding route to A2 fails: the concreteness of the ground in
`GroundedBeginnings.BeginningsHaveLastingGround` (statement `71df1177`) is one
of the clauses the route needs, beside the presence clause and well-founded
grounding. Under the inclusive reading of `IsAt`, a source of a beginning
after a concrete-empty moment that is present at that moment can only be
non-concrete.

`ConcreteEmptyHistory` is the special case of `EmptyTruthmaker.Empty` for the
presence predicate "concrete and present at some time of the history", and
`PossiblyConcreteEmptyHistory` the matching case of `EmptyTruthmaker.EmptyPossible`
(both checked in `Control.Certificate`). Applicability of every definition below
to reality remains OPEN.
-/

@[expose] public section

namespace TruthCore.Causality.EmptyMomentEmptyHistory

open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Modal.TemporalHistory
open TruthCore.Causality.InertEmptiness

/-- Some concrete individual is present at time `t` of history `v`: the
negation of `ConcreteEmptyAt`. -/
def PopulatedAt {W B T : Type} (h : History W B T) (Concrete : B → Prop)
    (v : W) (t : T) : Prop :=
  ∃ x, Concrete x ∧ h.IsAt v x t

/-- No moment strictly before `t` in history `v` is concrete-empty. Moments
incomparable with `t` are unconstrained. -/
def NoEmptyMomentBefore {W B T : Type} [Preorder T] (h : History W B T)
    (Concrete : B → Prop) (v : W) (t : T) : Prop :=
  ∀ s, s < t → ¬ ConcreteEmptyAt h Concrete v s

/-- History `v` is concrete-empty at every moment: an empty complete history.
Non-concrete individuals may be present, and individuals may exist at `v`
without being present at any moment. -/
def ConcreteEmptyHistory {W B T : Type} (h : History W B T) (Concrete : B → Prop)
    (v : W) : Prop :=
  ∀ t, ConcreteEmptyAt h Concrete v t

/-- Some history accessible from `w` is an empty complete history. A modal
claim about the frame; it says nothing about any moment of `w`. -/
def PossiblyConcreteEmptyHistory {W B T : Type} (h : History W B T)
    (Concrete : B → Prop) (w : W) : Prop :=
  ∃ v, h.ontic.frame.access w v ∧ ConcreteEmptyHistory h Concrete v

/-- The lasting-ground principle of `GroundedBeginnings` with the ground's
concreteness dropped: a concrete thing absent at `s` and present at a strictly
later `t` has a ground of any kind (concrete or not) present at `s` or at some
moment after `s`. Used only in the controls. -/
def BeginningsHaveLastingGroundOfAnyKind {W B T : Type} [Preorder T]
    (h : History W B T) (Concrete : B → Prop) (grounds : W → B → B → Prop) : Prop :=
  ∀ v x s t, Concrete x → s < t → ¬ h.IsAt v x s → h.IsAt v x t →
    ∃ y, grounds v y x ∧ (h.IsAt v y s ∨ ∃ u, s < u ∧ h.IsAt v y u)

namespace Control

open TruthCore.Causality.InertEmptiness.Control (universal all initialState exNihilo rooted)
open TruthCore.Causality.GroundedBeginnings
open TruthCore.Causality.GroundedBeginnings.Control (falseGroundsTrue noGrounds)

/-- Only individual `true` is concrete; individual `false` is a non-concrete
item (read as a law or proposition). -/
def concreteTrue : Bool → Prop := fun x => x = true

/-- An exogenous non-concrete source. At world `true`, the non-concrete
individual `false` is present at every time and the concrete individual `true`
only at time 1, so time 0 is concrete-empty. Both exist at world `true`; nothing
exists or is present at world `false`. -/
def exogenous : History Bool Bool Nat where
  ontic := { frame := universal, ExistsAt := fun w _ => w = true, Causes := fun _ _ _ => False }
  IsAt := fun w x t => w = true ∧ (x = false ∨ t = 1)
  now := 1

/-- `InertEmptiness.Control.initialState` over a frame of two disjoint
components: each world accesses only itself. -/
def initialStateDisjoint : History Bool Unit Nat where
  ontic := { frame := ⟨fun a b => a = b⟩, ExistsAt := fun w _ => w = true,
             Causes := fun _ _ _ => False }
  IsAt := fun w _ _ => w = true
  now := 1

/-- Every history begins empty: one individual, existing at both worlds and
present at each from time 1 on. Time 0 is concrete-empty in both histories, and
neither history is wholly empty. -/
def emptyStartEverywhere : History Bool Unit Nat where
  ontic := { frame := universal, ExistsAt := fun _ _ => True, Causes := fun _ _ _ => False }
  IsAt := fun _ _ t => 1 ≤ t
  now := 1

/-- Scope of inert emptiness, checked.
(1) For every history, Concrete predicate and preorder of times, inert
emptiness holds exactly when every populated moment has no concrete-empty
moment strictly before it.
(2) The empty complete history and its possibility are the cases of
`EmptyTruthmaker.Empty` and `EmptyTruthmaker.EmptyPossible` for the presence
predicate "concrete and present at some time of the history".
(3) `initialState` (universal frame): inert emptiness and presence-to-existence
hold, world `true` is populated at every time, world `false` is an empty
complete history accessible from `true`, `true` is accessible from `false`,
and no concrete individual is necessary at world `true`.
(4) `initialStateDisjoint`: the same presence as `initialState`, so inert
emptiness holds, but no empty complete history is possible at world `true`
while one is possible (actual) at world `false`.
(5) `emptyStartEverywhere`: presence-to-existence holds and no history
accessible from either world is an empty complete history, while inert
emptiness fails.
(6) `exogenous` with `false` grounding `true`: lasting grounds of any kind and
post-absence well-founded grounding hold, lasting concrete grounds fail, time 0
of world `true` is concrete-empty while the non-concrete `false` is present
there, presence-to-existence holds and inert emptiness fails. Post-absence
well-founded grounding holds here because the grounding relation restricted to
concrete things relates nothing.
(7) `exNihilo`: an empty complete history is accessible from world `true`, and
inert emptiness fails. With (3), (4) at world `true` and (5), all four
combinations of inert emptiness and an accessible empty complete history occur.
(8) `rooted` without grounds: inert emptiness holds and lasting concrete
grounds fail, so inert emptiness does not entail the lasting-ground premise. -/
def Certificate : Prop :=
  (∀ {W B T : Type} [Preorder T] (h : History W B T) (Concrete : B → Prop),
    EmptinessStaysEmpty h Concrete ↔
      ∀ v t, PopulatedAt h Concrete v t → NoEmptyMomentBefore h Concrete v t) ∧
  (∀ {W B T : Type} (h : History W B T) (Concrete : B → Prop),
    (∀ v, ConcreteEmptyHistory h Concrete v ↔
      TruthCore.Explanation.EmptyTruthmaker.Empty
        (fun v x => Concrete x ∧ ∃ t, h.IsAt v x t) v) ∧
    (∀ w, PossiblyConcreteEmptyHistory h Concrete w ↔
      TruthCore.Explanation.EmptyTruthmaker.EmptyPossible h.ontic.frame
        (fun v x => Concrete x ∧ ∃ t, h.IsAt v x t) w)) ∧
  (EmptinessStaysEmpty initialState all ∧
    CountTemporalNecessity.HistoryPresenceActual initialState ∧
    (∀ t, PopulatedAt initialState all true t) ∧
    ConcreteEmptyHistory initialState all false ∧
    PossiblyConcreteEmptyHistory initialState all true ∧
    universal.access false true ∧
    ¬ BruteFoundationBoundary.NecessaryConcreteAt
      ⟨initialState.ontic, all, fun _ _ _ => False⟩ true) ∧
  ((∀ v x t, initialStateDisjoint.IsAt v x t ↔ initialState.IsAt v x t) ∧
    EmptinessStaysEmpty initialStateDisjoint all ∧
    ¬ PossiblyConcreteEmptyHistory initialStateDisjoint all true ∧
    PossiblyConcreteEmptyHistory initialStateDisjoint all false) ∧
  (CountTemporalNecessity.HistoryPresenceActual emptyStartEverywhere ∧
    (∀ w, ¬ PossiblyConcreteEmptyHistory emptyStartEverywhere all w) ∧
    ¬ EmptinessStaysEmpty emptyStartEverywhere all) ∧
  (BeginningsHaveLastingGroundOfAnyKind exogenous concreteTrue falseGroundsTrue ∧
    PostAbsenceGroundingWellFounded exogenous concreteTrue falseGroundsTrue ∧
    ¬ BeginningsHaveLastingGround exogenous concreteTrue falseGroundsTrue ∧
    (ConcreteEmptyAt exogenous concreteTrue true 0 ∧ exogenous.IsAt true false 0) ∧
    CountTemporalNecessity.HistoryPresenceActual exogenous ∧
    ¬ EmptinessStaysEmpty exogenous concreteTrue) ∧
  (PossiblyConcreteEmptyHistory exNihilo all true ∧ ¬ EmptinessStaysEmpty exNihilo all) ∧
  (EmptinessStaysEmpty rooted all ∧ ¬ BeginningsHaveLastingGround rooted all noGrounds)

end Control

end TruthCore.Causality.EmptyMomentEmptyHistory
