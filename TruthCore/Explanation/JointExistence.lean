module

public import TruthCore.Explanation.ContributionDescent
public import TruthCore.Explanation.ExistentialInheritance

/-!
# Which input varies in a joint account of existence?

Analyst formulations for #143, attribution deferred. Records concern facts.
Mapping a contributor to an earlier existence fact, deciding where to stop
and preserving truth across worlds are distinct commitments.
See docs/notes/joint-existence.md.
-/

@[expose] public section

namespace TruthCore.Explanation.JointExistence

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistentialInheritance (ActualResources RulesPreserveTruth)
open TruthCore.Explanation.ExplanatoryClosure (Closed FullSupply)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength

variable {W B F G : Type}

/-- OPEN. At least one contributor of each admitted record for existence
is an eligible earlier existence fact. No demand on its other inputs. -/
def EligibleContributor (A : Arena W B F) (w : W) (c : B → Prop) (h : Groups F G) : Prop :=
  ∀ g, h.admitted g → ∀ x, h.effect g = A.exist x →
    ∃ y, A.exist y ∈ h.contributors g ∧ (graph A w c).edge y x

/-- OPEN. A designated existence fact can be taken as an input only at a
source. Other facts are unrestricted, even when they have earlier reasons. -/
def SourceStops (A : Arena W B F) (w : W) (c : B → Prop) (stop : F → Prop) : Prop :=
  ∀ x, stop (A.exist x) → (graph A w c).Source x

/-- OPEN. A selected contingent existence fact admits a derivation demanding
every contributor of each chosen record. Keep the earlier truth condition. -/
def ContributorsAt (A : Arena W B F) (w : W) (h : Groups F G) (stop : F → Prop) : Prop :=
  SomeContingentExistenceAt A w →
    ∃ z, Contingent A w (A.exist z) ∧
      (∀ y, Earlier A w y z → A.holds w (A.exist y)) ∧ Supply h stop (A.exist z)

/-- OPEN. Demand the enablers too, throughout the derivation. -/
def JointAt (A : Arena W B F) (w : W) (h : Groups F G) (stop : F → Prop) : Prop :=
  SomeContingentExistenceAt A w →
    ∃ z, Contingent A w (A.exist z) ∧
      (∀ y, Earlier A w y z → A.holds w (A.exist y)) ∧ FullSupply h stop (A.exist z)

/-- Keep only the eligible contributors for tracing one path. The effect
index is explicit, so the existence map need not be injective. -/
def projected (A : Arena W B F) (w : W) (c : B → Prop) (h : Groups F G) : Groups B (G × B) where
  admitted := fun p => h.admitted p.1 ∧ h.effect p.1 = A.exist p.2
  contributors := fun p => {y | A.exist y ∈ h.contributors p.1 ∧ (graph A w c).edge y p.2}
  enablers := fun _ => ∅
  effect := Prod.snd

/-- Follow the missing inputs at the very world where the target fails.
The endpoint is contingent here and outside the designated existence facts. -/
def MissingInput : Prop :=
  ∀ (W B F G : Type) (m : Profile W B) (holds : W → F → Prop) (exist : B → F)
      (explains : W → F → F → Prop) (w : W) (h : Groups F G) (stop : F → Prop),
    let A := arenaOn m holds exist explains
    ActualResources A w h → RulesPreserveTruth A w h →
    SourceStops A w m.concrete stop → ContingentExistenceHasAncestor m holds exist explains w →
    ∀ f, holds w f → FullSupply h stop f → ∀ v, Access A w v → ¬ holds v f →
      ∃ s, stop s ∧ holds w s ∧ ¬ holds v s ∧ ¬ IsExistenceFact A s ∧
        Relation.ReflTransGen (fun r t => h.graph.edge r t ∧ ¬ holds v r) s f

namespace Model

/-- The selected records for LocalDescent.Example.arena. The left summand
indexes existence facts and the right summand other inputs. -/
inductive Row | first | second | next (n : Nat)

def records : Groups (Nat ⊕ Nat) Row where
  admitted := fun _ => True
  effect
    | .first => .inl 1
    | .second => .inl 2
    | .next n => .inr n
  contributors := fun g => {f | f = match g with
    | .first => .inl 0
    | .second => .inl 1
    | .next n => .inr (n+1)}
  enablers := fun g => {f | g = .second ∧ f = .inr 0}

def base (f : Nat ⊕ Nat) : Prop := f = .inl 0

def extended (f : Nat ⊕ Nat) : Prop := base f ∨ f = .inr 0

end Model

open TruthCore.Explanation.JointExistence.Model TruthCore.Explanation.LocalDescent.Example in
/-- Compare two stopping policies at the same contingent existence fact. -/
def Comparison : Prop :=
  ActualResources arena false records ∧ RulesPreserveTruth arena false records ∧
  (∀ g, ∀ f ∈ records.members g, reasons false f (records.effect g)) ∧
  ContingentExistenceHasAncestor mixed holds .inl reasons false ∧
  EligibleContributor arena false mixed.concrete records ∧
  SourceStops arena false mixed.concrete base ∧ SourceStops arena false mixed.concrete extended ∧
  Contingent arena false (.inl 2) ∧ Closed records base (.inl 2) ∧
  (∀ n, records.graph.edge (.inr (n+1)) (.inr n)) ∧
  Supply records base (.inl 2) ∧ ContributorsAt arena false records base ∧
  DeterminationAt arena false mixed.concrete ∧
  ¬ FullSupply records base (.inl 2) ∧ ¬ JointAt arena false records base ∧
  FullSupply records extended (.inl 2) ∧ JointAt arena false records extended ∧
  (∀ v, holds v (.inr 0) ↔ holds v (.inl 2)) ∧
  (holds true (.inl 1) ∧ ¬ holds true (.inl 2))

end TruthCore.Explanation.JointExistence
