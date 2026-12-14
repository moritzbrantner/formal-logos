module

public import TruthCore.Explanation.ValueSelection
public import TruthCore.Causality.AxiarchicFoundation

/-!
# Reasons for existence and for favouring (#2145, X1)

Analyst formulations with attribution deferred. The locus of the item through
which an alternative figures in a favouring and the reasons admitted for the
favouring are separate questions. See `docs/notes/abstract-value-foundation.md`.
-/

@[expose] public section

namespace TruthCore.Explanation.ValueIndependence

open TruthCore.Causality.AxiarchicFoundation
open TruthCore.Causality.GoodFavouring (Profile)
open TruthCore.Explanation.PSRStrength (Arena)

variable {W B F D S X C : Type}

/-- OPEN scope restriction. There may be several profiles, or no favouring. -/
def SoleFavouringBearer (Has : B → D → Prop) (favours : Profile S X → D) (a : B) : Prop :=
  ∀ b φ, Has b (favours φ) → b = a

/-- OPEN. `fact b φ` names the fact that b has the favouring profile φ.
For an independent item assigned to an absent input, explain that profile
by some fact other than b's existence. No identification of the item with
the reason and no causal or necessitating force are assumed. -/
def IndependentItemRequiresReason (A : Arena W B F) (w : W)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F)
    (Present : S → X → Prop) (stand : B → X → C) (Contains Produces : B → C → Prop) : Prop :=
  ∀ b φ s x, Has b (favours φ) → ¬ Present s x → Independent Contains Produces b (stand b x) →
    ∃ r, r ≠ A.exist b ∧ A.explains w r (fact b φ)

/-- OPEN. At the selected bearer, each reason other than its existence
for a favouring it has is also a reason for its existence. Mere agreement
of the facts in truth value at every world is insufficient. -/
def FavouringReasonsExplainExistence (A : Arena W B F) (w : W) (a : B)
    (Has : B → D → Prop) (favours : Profile S X → D) (fact : B → Profile S X → F) : Prop :=
  ∀ φ r, Has a (favours φ) → r ≠ A.exist a → A.explains w r (fact a φ) →
    A.explains w r (A.exist a)

namespace Control

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AbstractValueFoundation.Control (prof rootedE rootCauses)
open TruthCore.Explanation.PSRStrength (Coherent ContingentPSR)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits Scenario)
open TruthCore.Causality.ImpersonalFoundationJoint.Control
  (personalSrc favTok hasSrc noInputs gg)
open TruthCore.Causality.AxiarchicFoundation.Control

/-- The selected concrete ground of the companion is the common member. -/
def frame := { prof rootedE (fun _ => True) with
  grounds := fun w y x => w = false ∧ y = true ∧ x = false }

/-- Keep the actual comparison and the realized alternatives of the
changing population. Include the bearer in both maxima. -/
def account : ValueAccount Bool Bool Outcome :=
  { ValueSelection.Example.changing (better .actual) with
    ontic := frame.ontic
    inhabits := fun x b => match x with
      | .c => True
      | .d => b = true
      | _ => False }

/-- Facts are individuated more finely than their patterns of truth. -/
inductive Fact
  | ex (b : Bool)
  | law
  | favouring
  | act

def holds (w : Bool) : Fact → Prop
  | .ex b => account.ontic.ExistsAt w b
  | .law => PermissiveLaw account
  | .favouring => hasSrc personalSrc true (favTok better)
  | .act => account.realized w .c

/-- The two switches admit the permissive law as a reason for existence
and for favouring respectively. The contingent exercise and its consequent
keep their reasons from the rooted control. -/
def arena (e f : Bool) : Arena Bool Bool Fact :=
  arenaOn frame holds .ex fun w r t =>
    (r = .law ∧ ((e = true ∧ t = .ex true) ∨ (f = true ∧ t = .favouring))) ∨
    (w = false ∧ ((r = .ex true ∧ t = .act) ∨ (r = .act ∧ t = .ex false)))

/-- Only the pair (true, better) is held. -/
def token (_ : Bool) (_ : Profile Scenario Outcome) := Fact.favouring

def transfer (e f : Bool) : Prop :=
  FavouringReasonsExplainExistence (arena e f) false true (hasSrc personalSrc) favTok token

def guidance (e f : Bool) (k : Outcome → Item) : Prop :=
  IndependentItemRequiresReason (arena e f) false (hasSrc personalSrc) favTok token
    noInputs (standVia k) contains produces

/-- One actual root at false, two worlds, one necessary individual and one
contingent companion. The two explanation assignments and the two locations
of the items vary independently. -/
def ValueIndependenceControls : Prop :=
  PermissiveLaw account ∧ ExclusiveRealization account ∧ ExistenceThroughRealization account ∧
  (∀ x, Undominated account x → account.inhabits x true) ∧
  NecessaryAt frame.ontic false true ∧ (∀ b, ActualRoot frame false b ↔ b = true) ∧
  SoleFavouringBearer (hasSrc personalSrc) favTok true ∧
  hasSrc personalSrc true (favTok better) ∧ gg better ∧ irrefl personalSrc ∧
  realized personalSrc Item.inner (relVia Item.inner) ∧ own personalSrc Item.inner ∧
  realized personalSrc Item.realm (relVia Item.realm) ∧ ¬ own personalSrc Item.realm ∧
  ∀ e f, let A := arena e f
    Coherent A ∧ FactiveWellFoundedAt A false ∧ ContingentPSR A false ∧
    SomeContingentExistenceAt A false ∧ ContingentExistenceNecessitatedAt A false ∧
    ContingentExistenceReasonsAreExercisesAt A rootCauses () false ∧
    (∀ v, A.holds v .favouring ↔ A.holds v (A.exist true)) ∧
    (∀ r, A.explains false r (A.exist true) ↔ r = .law ∧ e = true) ∧
    (∀ r, A.explains false r .favouring ↔ r = .law ∧ f = true) ∧
    (UnderivedInclusivelyAt A false true ↔ e = false) ∧
    (transfer e f ↔ (f = true → e = true)) ∧
    guidance e f Item.inner ∧ (guidance e f Item.realm ↔ f = true)

end Control
end TruthCore.Explanation.ValueIndependence
