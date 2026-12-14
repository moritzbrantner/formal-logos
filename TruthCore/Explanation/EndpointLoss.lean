module

public import TruthCore.Explanation.AncestryEvidence
public import TruthCore.Explanation.ExistenceDesignation
public import TruthCore.Explanation.ExistentialInheritance

/-!
# Identifying a path by controlled losses

Analyst tests for #143, attribution deferred. See docs/notes/endpoint-loss.md.
A loss record lists candidates, not a jointly exercised mechanism.
-/

@[expose] public section

namespace TruthCore.Explanation.EndpointLoss

open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.AncestryEvidence (Covered OneBrute)
open TruthCore.Explanation.ExistenceDesignation (tag tagged)
open TruthCore.Explanation.ExistencePSR (ExistenceFact)
open TruthCore.Explanation.ExistentialInheritance (ActualResources RulesPreserveTruth)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

variable {W B F G : Type}

/-- Every selected loss has at least one candidate which actually stands in
R to that output. Different losses of one output can use different links. -/
def Fits (h : Groups F G) (R : F → F → Prop) : Prop :=
  ∀ g, h.admitted g → ∃ p ∈ h.contributors g, R p (h.effect g)

/-- Here Supply tracks what follows under every resolution of alternatives.
With distinct endpoints the path is nonempty. -/
def Identification : Prop :=
  ∀ (F G : Type) (h : Groups F G),
    ((∃ R, Fits h R) ↔ ∀ g, h.admitted g → (h.contributors g).Nonempty) ∧
    ((∃ R, Fits h R) → ∀ u t : F, u ≠ t → (Supply h (· = u) t ↔
      ∀ R, Fits h R → Relation.TransGen R u t))

/-- Test only outputs counted as undisturbed in a selected comparison.
The candidates are possible inputs listed before reading off losses. -/
def losses (A : Arena W B F) (w : W) (test : W → F → Prop)
    (candidate : F → F → Prop) : Groups F (W × F) where
  admitted g := Access A w g.1 ∧ test g.1 g.2 ∧ A.holds w g.2 ∧ ¬ A.holds g.1 g.2
  contributors g := {p | candidate p g.2 ∧ A.holds w p ∧ ¬ A.holds g.1 p}
  enablers _ := ∅
  effect := Prod.snd

/-- Sufficient independent conditions on a supplied table of actual rules.
A tested output that holds has an active record with stable enablers and
candidate contributors credited as reasons. These premises are OPEN. -/
def RecordTest : Prop :=
  ∀ (W B F G : Type) (A : Arena W B F) (w : W) (test : W → F → Prop)
    (candidate : F → F → Prop) (h : Groups F G),
    ActualResources A w h → RulesPreserveTruth A w h →
    (∀ v t, Access A w v → test v t → A.holds w t →
      ∃ g, h.admitted g ∧ h.effect g = t ∧
        (∀ e ∈ h.enablers g, A.holds v e) ∧
        ∀ p ∈ h.contributors g, candidate p t ∧ A.explains w p t) →
    Fits (losses A w test candidate) (A.explains w)

/-- The criterion is limited to contingent inputs, even if a necessary
concrete individual actually explains the endpoint. -/
def LocalTest : Prop :=
  ∀ (W B F : Type) (A : Arena W B F) (w : W) (test : W → F → Prop)
    (candidate : F → F → Prop) (c : B → Prop) (y x : B),
    let h := losses A w test candidate
    A.exist y ≠ A.exist x → Fits h (A.explains w) →
    Supply h (· = A.exist y) (A.exist x) →
    Earlier A w y x ∧ Contingent A w (A.exist y) ∧ Covered A w c {x} ∧
    (Coherent A → ¬ NecessaryAt A.ontic w y)

namespace Example

abbrev World := Bool × Bool
abbrev Item := ExistenceFact Bool ⊕ Bool

def here : World := (true, true)
def donor : Item := tag true
def target : Item := tag false
def middle : Item := .inr true
def condition : Item := .inr false

/-- Two tied alternatives. One contains both individuals, one neither. -/
def profile : TruthCore.Causality.BruteFoundationBoundary.Profile World Bool where
  ontic := ⟨⟨fun _ _ => True⟩, fun w _ => w.1 = true, fun _ _ _ => False⟩
  concrete := fun _ => True
  grounds := fun _ _ _ => False

def value : ValueAccount World Bool Bool :=
  ⟨profile.ontic, fun _ _ => False, fun w a => w.1 = a, fun a _ => a = true⟩

/-- The extra labels report realization of the populated alternative and
a condition that can also hold without this realization. -/
def other (w : World) (i : Bool) :=
  if i then value.realized w true else w.2 = true

def table (R : Item → Item → Prop) :=
  tagged profile other fun w r t => w = here ∧ R r t

def positive (r t : Item) :=
  (r = donor ∧ t = middle) ∨ (r = middle ∧ t = target)

def brute (r t : Item) := r = target ∧ (t = donor ∨ t = middle)

def selection (r t : Item) :=
  (r = condition ∧ t = middle) ∨ (r = middle ∧ (t = target ∨ t = donor))

def candidates (r t : Item) :=
  (t = middle ∧ (r = donor ∨ r = condition)) ∨
  (t = target ∧ (r = middle ∨ r = condition))

/-- The comparison has an empty population. Vary whether the other
condition continues to hold. Both outputs are selected for testing. -/
def trial (keep : Bool) (v : World) (t : Item) :=
  v = (false, keep) ∧ (t = middle ∨ t = target)

def observations (keep : Bool) := losses (table positive) here (trial keep) candidates

def traced (keep : Bool) := Supply (observations keep) (· = donor) target

/-- A table of two contributing steps proposed for the positive case. -/
def records : Groups Item Bool where
  admitted _ := True
  effect i := if i then middle else target
  contributors i := {p | p = if i then donor else middle}
  enablers _ := ∅

def Controls : Prop :=
  BareValueFoundationAt value profile.concrete here ∧ ExclusiveRealization value ∧
  (∀ R, Coherent (table R) ∧ (table R).holds = (table positive).holds ∧
    Contingent (table R) here target ∧
    ∀ k, losses (table R) here (trial k) candidates = observations k) ∧
  ActualResources (table positive) here records ∧ RulesPreserveTruth (table positive) here records ∧
  OneBrute (table brute) here profile.concrete false ∧
  ¬ Covered (table selection) here profile.concrete {false} ∧
  (∀ k, Fits (observations k) ((table positive).explains here) ∧
    ¬ Fits (observations k) ((table brute).explains here) ∧
    (Fits (observations k) ((table selection).explains here) ↔ k = false) ∧
    (traced k ↔ k = true)) ∧
  Covered (table positive) here profile.concrete {false} ∧
  ¬ Covered (table positive) here profile.concrete {true}

end Example
end TruthCore.Explanation.EndpointLoss
