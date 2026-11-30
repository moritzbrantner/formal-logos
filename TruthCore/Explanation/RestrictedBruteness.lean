module

public import TruthCore.Explanation.BruteContingencyParity

/-!
# Component-local laws and global restrictions on brute existence

Analyst formulations for existence PSR 608a262d and rival b36104ba;
attribution deferred. This makes the disconnected-component question in the
containment investigations precise. It does not reopen #2015's rejected
demand-propagation argument.

`copies` keeps the SAME worlds, accessibility, moments and respects. Each
index names a simultaneous, isolated copy of the entire supplied being
inventory. Every shared-frame primitive is copied within a component; there
are no cross-component links. The existing #312 reason relation is copied,
not strengthened into causal or adequate explanation.

This is a construction of formal interpretations, NOT an admission theorem
about metaphysical possibilities. Global uniqueness, exhaustive generation
by one bearer, and laws quantified over the enlarged inventory need not
survive. An intrinsic nature could entail such a global constraint: intrinsic
does not mean component-local. Unary qualitative assignments can be pulled
back along `Prod.fst`, but this does not establish their metaphysical fidelity.
Neither the existence of a brute bearer nor this construction warrants
recombination. Disconnected copies provide no influence on the old component,
no arbitrary law variation, and no epistemic unreliability.
-/

@[expose] public section

namespace TruthCore.Explanation.RestrictedBruteness

open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.German.Kant.CosmologicalInference (ContingentAt NecessaryAt)
open TruthCore.Explanation.ExistencePSR (Reason ExistenceFact Sound)
open TruthCore.Explanation.BruteContingencyParity
  (reasonModel NoBruteContingentExistenceAt BruteContingentBeingAt)

variable {W B T R I : Type}

/-- Simultaneous isolated copies, indexed by `I`. Within each component the
supplied frame is unchanged under the fixed embedding `x ↦ (x,i)`. The
component tag is a stipulated individuation device, not a metaphysical
principle licensing qualitatively identical distinct foundations. -/
def copies (F : CausalityFrame W B T R) (I : Type) :
    CausalityFrame W (B × I) T R where
  history := {
    ontic := {
      frame := F.history.ontic.frame
      ExistsAt := fun w x => F.history.ontic.ExistsAt w x.1
      Causes := fun w y x => y.2 = x.2 ∧ F.history.ontic.Causes w y.1 x.1 }
    IsAt := fun w x t => F.history.IsAt w x.1 t
    now := F.history.now }
  GivesAt := fun w y x t => y.2 = x.2 ∧ F.GivesAt w y.1 x.1 t
  CausesIn := fun y x r => y.2 = x.2 ∧ F.CausesIn y.1 x.1 r
  MovesIn := fun y x r => y.2 = x.2 ∧ F.MovesIn y.1 x.1 r
  DependsForBeing := fun x y => x.2 = y.2 ∧ F.DependsForBeing x.1 y.1
  PriorSimply := fun y x => y.2 = x.2 ∧ F.PriorSimply y.1 x.1
  esse := F.esse

/-- A token about the corresponding bearer in one fixed component. The tag
`intrinsic` retains the original token semantics, not intrinsic adequacy. -/
def copyReason (r : Reason B) (i : I) : Reason (B × I) :=
  match r with
  | .intrinsic x => .intrinsic (x, i)
  | .circumstance x => .circumstance (x, i)

/-- Copy exactly the old reason edges within each component, with none
between components. In particular a previously unreasoned bearer acquires
no reason, and every original explanation token remains available. -/
def copyExplains (ex : W → Reason B → ExistenceFact B → Prop) :
    W → Reason (B × I) → ExistenceFact (B × I) → Prop
  | w, .intrinsic y, .fact x => y.2 = x.2 ∧ ex w (.intrinsic y.1) (.fact x.1)
  | w, .circumstance y, .fact x =>
      y.2 = x.2 ∧ ex w (.circumstance y.1) (.fact x.1)

/-- The matrix of the existing stronger rival `BruteContingentBeingAt`,
with its witness exposed. Contingency alone and absence of a reason alone
are weaker than this conjunction. There is no new explanatory primitive. -/
def BruteBearer (F : CausalityFrame W B T R)
    (ex : W → Reason B → ExistenceFact B → Prop) (w : W) (x : B) : Prop :=
  ContingentAt F.history.ontic w x ∧
    (¬ ∃ c, c ≠ x ∧ F.CausesIn c x F.esse) ∧
    ¬ ∃ r, ex w r (.fact x)

/-- A genuinely global bound on the selected world's brute bearers. This is
an optional restriction, not an explanation of why its sole bearer exists. -/
def AtMostOneBrute (F : CausalityFrame W B T R)
    (ex : W → Reason B → ExistenceFact B → Prop) (w : W) : Prop :=
  ∀ x y, BruteBearer F ex w x → BruteBearer F ex w y → x = y

/-- Exact within-component preservation for every primitive of the supplied
frame, including its distinguished moment and respect. This quantifies only
over endpoints inside ONE component, not over all enlarged-domain laws. -/
def ComponentPreserved (F : CausalityFrame W B T R) (I : Type) : Prop :=
  (copies F I).history.now = F.history.now ∧
  (copies F I).esse = F.esse ∧
  (∀ w v, (copies F I).history.ontic.frame.access w v ↔
    F.history.ontic.frame.access w v) ∧
  (∀ w x i, (copies F I).history.ontic.ExistsAt w (x, i) ↔
    F.history.ontic.ExistsAt w x) ∧
  (∀ w x i t, (copies F I).history.IsAt w (x, i) t ↔ F.history.IsAt w x t) ∧
  (∀ w y x i, (copies F I).history.ontic.Causes w (y, i) (x, i) ↔
    F.history.ontic.Causes w y x) ∧
  (∀ w y x i t, (copies F I).GivesAt w (y, i) (x, i) t ↔ F.GivesAt w y x t) ∧
  (∀ y x i r, (copies F I).CausesIn (y, i) (x, i) r ↔ F.CausesIn y x r) ∧
  (∀ y x i r, (copies F I).MovesIn (y, i) (x, i) r ↔ F.MovesIn y x r) ∧
  (∀ x y i, (copies F I).DependsForBeing (x, i) (y, i) ↔ F.DependsForBeing x y) ∧
  (∀ y x i, (copies F I).PriorSimply (y, i) (x, i) ↔ F.PriorSimply y x)

/-- The copies have no causal, dependence or priority links across tags in
any of the supplied frame's senses. These exclusions are constructional;
they do not establish that real additions would remain isolated. -/
def ComponentsIsolated (F : CausalityFrame W B T R) (I : Type) : Prop :=
  ∀ (i j : I), i ≠ j → ∀ w x y t r,
    ¬ (copies F I).history.ontic.Causes w (x, i) (y, j) ∧
    ¬ (copies F I).GivesAt w (x, i) (y, j) t ∧
    ¬ (copies F I).CausesIn (x, i) (y, j) r ∧
    ¬ (copies F I).MovesIn (x, i) (y, j) r ∧
    ¬ (copies F I).DependsForBeing (x, i) (y, j) ∧
    ¬ (copies F I).PriorSimply (x, i) (y, j)

/-- Closed construction certificate. Supplying `i : I` makes the index
inhabited for the reverse coverage implication; empty-copy vacuity is not
used. No metaphysical admissibility or adequacy claim occurs in the type. -/
def LocalPreservation : Prop :=
  ∀ (W B T R I : Type) (F : CausalityFrame W B T R)
    (ex : W → Reason B → ExistenceFact B → Prop) (i : I),
    ComponentPreserved F I ∧ ComponentsIsolated F I ∧
    (∀ w x, ContingentAt (copies F I).history.ontic w (x, i) ↔
      ContingentAt F.history.ontic w x) ∧
    (∀ w x, NecessaryAt (copies F I).history.ontic w (x, i) ↔
      NecessaryAt F.history.ontic w x) ∧
    (∀ w x r, copyExplains ex w (copyReason r i) (.fact (x, i)) ↔
      ex w r (.fact x)) ∧
    (∀ w x, (∃ r, copyExplains ex w r (.fact (x, i))) ↔
      ∃ r, ex w r (.fact x)) ∧
    (Sound (reasonModel F ex) →
      Sound (reasonModel (copies F I) (copyExplains ex))) ∧
    (∀ w, NoBruteContingentExistenceAt
      (reasonModel (copies F I) (copyExplains ex)) w ↔
      NoBruteContingentExistenceAt (reasonModel F ex) w) ∧
    (∀ w x, BruteBearer (copies F I) (copyExplains ex) w (x, i) ↔
      BruteBearer F ex w x)

/-- A global uniqueness restriction can reject a two-copy interpretation
despite exact local preservation. Necessary status is copied as well: this
diagnostic gives neither brute nor necessary foundations a uniqueness
exemption. The last conjunct reuses an existing nonempty brute-first model
to witness that the brute antecedent is satisfiable in the formal semantics.
The model has no explanation tokens; it is a nonvacuity control, not the
strongest rival with adequate downstream explanations. -/
def MultiplicityBoundary : Prop :=
  (∀ (W B T R : Type) (F : CausalityFrame W B T R)
    (ex : W → Reason B → ExistenceFact B → Prop) (w : W),
    BruteContingentBeingAt F (reasonModel F ex) w →
      (∃ x y, x ≠ y ∧
        BruteBearer (copies F Bool) (copyExplains ex) w x ∧
        BruteBearer (copies F Bool) (copyExplains ex) w y) ∧
      ¬ AtMostOneBrute (copies F Bool) (copyExplains ex) w) ∧
  (∀ (W B T R : Type) (F : CausalityFrame W B T R) (w : W) (x : B),
    F.history.ontic.ExistsAt w x → NecessaryAt F.history.ontic w x →
      ∃ y z, y ≠ z ∧
        (copies F Bool).history.ontic.ExistsAt w y ∧
        (copies F Bool).history.ontic.ExistsAt w z ∧
        NecessaryAt (copies F Bool).history.ontic w y ∧
        NecessaryAt (copies F Bool).history.ontic w z) ∧
  BruteContingentBeingAt TruthCore.Causality.FirstMoverNecessity.Model.bruteFirst
    (reasonModel TruthCore.Causality.FirstMoverNecessity.Model.bruteFirst
      TruthCore.Explanation.BruteContingencyParity.noReasons) true

end TruthCore.Explanation.RestrictedBruteness
