module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TruthCore.Explanation.ContributionDescent
public import TruthCore.Explanation.PSRSelfApplication
public import TruthCore.Logic.ContrastiveWorldview
public import TruthCore.Logic.EpistemicAccuracy

/-!
# When success in tracing existence gives evidence for universal ancestry

Analyst comparison for #143. Attribution deferred. The hypothesis pair is
local to this test. All reports concern ancestry in precisely the sense of
a96fb7a4. See docs/notes/ancestry-evidence.md for application limits.
-/

@[expose] public section

namespace TruthCore.Explanation.AncestryEvidence

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ContributionDescent (graph)
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.PSRSelfApplication (BruteAt)
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic.ContrastiveWorldview
open TruthCore.Logic.EpistemicAccuracy (error)
open scoped Classical

variable {W B F I : Type}

/-- Every selected individual has the required incoming path.
Contingency of each target is a separate condition on selection. -/
def Covered (A : Arena W B F) (w : W) (concrete : B → Prop) (targets : Set B) : Prop :=
  ∀ x ∈ targets, ∃ y, (graph A w concrete).edge y x

/-- A rival at the level of existence facts. That of b is contingent
and has no reason. Every other contingent existence fact has ancestry. -/
def OneBrute (A : Arena W B F) (w : W) (concrete : B → Prop) (b : B) : Prop :=
  BruteAt A w (A.exist b) ∧ Covered A w concrete {x | x ≠ b ∧ Contingent A w (A.exist x)}

/-- Marginal likelihood of a report that every search succeeded. The
finite draw i selects a whole panel. Its conditional reporting rates
when covered and when deficient are good i and bad i respectively.
No independence between searches on a panel is required. -/
noncomputable def likelihood [Fintype I] (panel : I → Set B) (mass good bad : I → ℚ)
    (A : Arena W B F) (w : W) (concrete : B → Prop) : ℚ :=
  ∑ i, mass i * if Covered A w concrete (panel i) then good i else bad i

/-- Only panels reaching the candidate exception contribute here. -/
noncomputable def exposure [Fintype I] (panel : I → Set B) (mass good bad : I → ℚ)
    (b : B) : ℚ :=
  ∑ i, if b ∈ panel i then mass i * (good i - bad i) else 0

/-- An upward revision with strictly lower expected squared error than
keeping the prior, evaluated under the conditional assessment. -/
def AccuracyGain (c : Comparison) : Prop :=
  c.prior < posteriorW c ∧
  error (posteriorW c) (posteriorW c) < error (posteriorW c) c.prior

/-- For a choice between answers yes and no, prefer yes exactly when
it has strictly lower conditional expected error. This is a comparison
of answers, not a requirement to assign credence one to the winner. -/
def PreferYes (c : Comparison) : Prop :=
  error (posteriorW c) 1 < error (posteriorW c) 0

/-- Compare two interpretations on the same roster of targets. The
identity of the randomly selected panel is not part of the evidence.
The rates, sampling law, prior and interpretation of the pair are inputs. -/
def EvidenceTest : Prop :=
  ∀ (W B F I : Type) [Fintype I] (m : Profile W B)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop) (w : W)
    (V : Arena W B F) (concrete : B → Prop) (b : B)
    (panel : I → Set B) (mass good bad : I → ℚ) (c : Comparison),
    let U := arenaOn m holds exist explains
    ContingentExistenceHasAncestor m holds exist explains w →
    OneBrute V w concrete b →
    (∀ i, ∀ x ∈ panel i, Contingent U w (exist x) ∧ Contingent V w (V.exist x)) →
    (∑ i, mass i) = 1 →
    (∀ i, 0 ≤ mass i ∧ 0 ≤ bad i ∧ bad i ≤ good i ∧ good i ≤ 1) →
    c.likelihoodW = likelihood panel mass good bad U w m.concrete →
    c.likelihoodV = likelihood panel mass good bad V w concrete →
    let d := exposure panel mass good bad b
    c.likelihoodW - c.likelihoodV = d ∧
    (AccuracyGain c ↔ ∃ i, 0 < mass i ∧ b ∈ panel i ∧ bad i < good i) ∧
    (posteriorW c = c.prior ↔ d = 0) ∧
    (PreferYes c ↔ (1 - c.prior) * (c.likelihoodW - d) < c.prior * c.likelihoodW)

namespace Example

/-- At false all positive numbers exist, at true none. Only the universal
profile adds 0 at both worlds. No grounds or causes are assigned. -/
def profile (u : Bool) : Profile Bool Nat where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v n => (n = 0 ∧ u = true) ∨ (0 < n ∧ v = false)
             Causes := fun _ _ _ => False }
  concrete := fun _ => True
  grounds := fun _ _ _ => False

def reasons (u v : Bool) (y x : Nat) : Prop :=
  v = false ∧ ((u = true ∧ y = 0 ∧ x = 1) ∨ (y = 1 ∧ 1 < x))

def arena (u : Bool) :=
  arenaOn (profile u) (profile u).ontic.ExistsAt id (reasons u)

/-- Every panel asks about 2 through k+2. With the wider design the
second panel also asks about 1. Its sampling probability is 3/4. -/
def panel (k : Nat) (wide i : Bool) : Set Nat :=
  {x | (1 < x ∧ x ≤ k + 2) ∨ (x = 1 ∧ wide = true ∧ i = true)}

def weight (i : Bool) : ℚ := if i then 3/4 else 1/4

def comparison (wide : Bool) : Comparison :=
  ⟨1/2, 1, if wide then 1/4 else 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by cases wide <;> norm_num, by cases wide <;> norm_num⟩

end Example

open Example in
/-- Both profiles satisfy the other premises of the well-founded route.
For arbitrarily many shared downstream successes the narrow design has
no gain. The wider design favors universal ancestry in the same pair. -/
def SearchControls : Prop :=
  (∀ u, Coherent (arena u) ∧ FactiveWellFoundedAt (arena u) false ∧
    SomeContingentExistenceAt (arena u) false ∧
    NecessarySupportHasReasonPath (profile u) false id (reasons u) ∧
    ∀ x, 1 < x → reasons u false 1 x) ∧
  ContingentExistenceHasAncestor (profile true) (profile true).ontic.ExistsAt
    id (reasons true) false ∧ NecessaryActualRootAt (profile true) false ∧
  OneBrute (arena false) false (profile false).concrete 1 ∧
  ¬ NecessaryConcreteAt (profile false) false ∧
  ∀ k wide, let c := comparison wide
    (∀ i, ∀ x ∈ panel k wide i, ∀ u, Contingent (arena u) false x) ∧
    (∑ i, weight i) = 1 ∧
    c.likelihoodW = likelihood (panel k wide) weight (fun _ => 1) (fun _ => 0)
      (arena true) false (profile true).concrete ∧
    c.likelihoodV = likelihood (panel k wide) weight (fun _ => 1) (fun _ => 0)
      (arena false) false (profile false).concrete ∧
    posteriorW c = (if wide then 4/5 else 1/2) ∧
    (AccuracyGain c ↔ wide = true) ∧ (PreferYes c ↔ wide = true)

end TruthCore.Explanation.AncestryEvidence
