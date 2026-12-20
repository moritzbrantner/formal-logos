module

public import TruthCore.Explanation.ContributionDescent

/-!
# When does the designated fact say that this individual exists?

Analyst tests for #143. Attribution deferred. See docs/notes/existence-designation.md.
-/

@[expose] public section

namespace TruthCore.Explanation.ExistenceDesignation

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn SomeContingentExistenceAt)
open TruthCore.Explanation.ContributionDescent (DeterminationAt)
open TruthCore.Explanation.ContributionDescent.Model (links)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)
open TruthCore.Explanation.ExistenceAncestry.Control (chain)
open TruthCore.Explanation.ExistencePSR (ExistenceFact)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.LocalDescent.Example (mixed)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Explanation.PSRStrength
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

variable {W B F : Type}

/-- OPEN for a supplied designation. Each positive answer is correct at the
selected world and at any world accessible from it. Omissions are allowed. -/
def SoundAt (A : Arena W B F) (w : W) : Prop :=
  ∀ v, v = w ∨ Access A w v → ∀ x, A.holds v (A.exist x) → A.ontic.ExistsAt v x

/-- Different individuals have distinct tags even when they always coexist. -/
def tag (x : B) : ExistenceFact B ⊕ F := .inl (.fact x)

def taggedHolds (m : Profile W B) (holds : W → F → Prop) (w : W) :
    ExistenceFact B ⊕ F → Prop
  | .inl (.fact x) => m.ontic.ExistsAt w x
  | .inr f => holds w f

/-- Any reasons may be proposed. Neither their truth nor their adequacy
is built into the interpretation of the tags. -/
def tagged (m : Profile W B) (holds : W → F → Prop)
    (explains : W → (ExistenceFact B ⊕ F) → (ExistenceFact B ⊕ F) → Prop) :=
  arenaOn m (taggedHolds m holds) tag explains

/-- Keep the old arrows alone. -/
def retain (explains : W → F → F → Prop) (w : W) :
    (ExistenceFact B ⊕ F) → (ExistenceFact B ⊕ F) → Prop
  | _, .inl _ => False
  | .inl _, .inr _ => False
  | .inr r, .inr f => explains w r f

/-- Identify each tag with its old designation. -/
def forget (exist : B → F) : ExistenceFact B ⊕ F → F
  | .inl (.fact x) => exist x
  | .inr f => f

/-- The extra convention that every reason link respects this identification. -/
def transfer (exist : B → F) (explains : W → F → F → Prop)
    (w : W) (r f : ExistenceFact B ⊕ F) : Prop :=
  explains w (forget exist r) (forget exist f)

/-- A truth test and two treatments of the arrows on the same extended facts. -/
def TagTest : Prop :=
  ∀ (W B F : Type) (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop),
    let A := arenaOn m holds exist explains
    let T := tagged m holds (retain explains)
    let U := tagged m holds (transfer exist explains)
    (∀ arrows, Coherent (tagged m holds arrows)) ∧
    Function.Injective T.exist ∧
    (∀ w f, T.holds w (.inr f) ↔ A.holds w f) ∧
    (∀ w r f, T.explains w (.inr r) (.inr f) ↔ A.explains w r f) ∧
    (∀ w y x, ¬ Earlier T w y x) ∧
    (∀ w, SomeContingentExistenceAt T w →
      ¬ ContingentExistenceHasAncestor m T.holds T.exist T.explains w) ∧
    (Coherent A ↔ ∀ w f, T.holds w f ↔ A.holds w (forget exist f)) ∧
    (∀ w y x, Earlier U w y x ↔ Earlier A w y x) ∧
    (¬ Coherent A ↔ ∃ w x, (A.holds w (exist x) ∧ ¬ m.ontic.ExistsAt w x) ∨
      (m.ontic.ExistsAt w x ∧ ¬ A.holds w (exist x)))

namespace Example

/-- Same ontology and reason graph. The labels 0 and 1 are true even at
the empty world. Shifting every designation by two avoids both labels. -/
def wrong := arenaOn chain mixed.ontic.ExistsAt id links
def correct := arenaOn chain mixed.ontic.ExistsAt (· + 2) links

/-- All individuals now exist at both worlds, with the original grounding. -/
def full : Profile Bool Nat :=
  { mixed with ontic := { mixed.ontic with ExistsAt := fun _ _ => True } }

def partialReport := arenaOn full mixed.ontic.ExistsAt id links

/-- Changing only the designation can leave all answers here correct.
An omission can preserve the root inference while losing contingency
of the individual. -/
def Controls : Prop :=
  Coherent correct ∧ ¬ Coherent wrong ∧
  (∀ x, wrong.holds false (wrong.exist x) ↔ wrong.ontic.ExistsAt false x) ∧
  Access wrong false true ∧ wrong.holds true (wrong.exist 0) ∧
  ¬ wrong.ontic.ExistsAt true 0 ∧
  Factive wrong ∧ DeterminationAt wrong false chain.concrete ∧
  ContingentExistenceHasAncestor chain wrong.holds wrong.exist wrong.explains false ∧
  SomeContingentExistenceAt wrong false ∧
  NecessarySupportHasReasonPath chain false wrong.exist wrong.explains ∧
  ¬ NecessaryConcreteAt chain false ∧ ¬ NecessaryActualRootAt chain false ∧
  ContingentExistenceHasAncestor chain correct.holds correct.exist correct.explains false ∧
  SomeContingentExistenceAt correct false ∧ ¬ DeterminationAt correct false chain.concrete ∧
  SoundAt partialReport false ∧ ¬ Coherent partialReport ∧
  DeterminationAt partialReport false full.concrete ∧
  ContingentExistenceHasAncestor full partialReport.holds partialReport.exist
    partialReport.explains false ∧
  SomeContingentExistenceAt partialReport false ∧
  NecessarySupportHasReasonPath full false partialReport.exist partialReport.explains ∧
  (∀ x, NecessaryAt full.ontic false x) ∧ NecessaryActualRootAt full false

end Example
end TruthCore.Explanation.ExistenceDesignation
