module

public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import TruthCore.Logic.StoppingRuleDominance
public import TruthCore.Logic.EpistemicReasonDefinitionFork
public import TruthCore.Explanation.ContingentExistenceScope

/-! # Comparative epistemic reasons for a stopping point (#2315)

Analyst formulations, attribution deferred. The contents are accounts,
the considerations are comparisons against specified alternatives. Each
map is injective. The intended interpretation of their images is open.
Favorable bearing, attributed reasons, truth and actual belief remain
distinct. In particular there is no factivity or duty of assent assumption.
-/

@[expose] public section

namespace TruthCore.Logic.FoundationPreference

open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.ParetoDominance
open TruthCore.Logic.StoppingRuleDominance
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.StoppingPoints (Foundation NecessaryFact Terminal)
open TruthCore.Explanation.PSRSelfApplication (Scene BruteAt Supported)
open TruthCore.Explanation.ContingentExistenceScope (primitiveArena primitiveInquiry primitiveHolds)
open TruthCore.Explanation.ContingentPSRProjection (ExistenceProjectionAt)
open TruthCore.Explanation.ExistencePSR (ExistenceFact Reason)
open TruthCore.Explanation.BruteContingencyParity (NoBruteContingentExistenceAt)

set_option synthInstance.maxSize 4096

abbrev Profile (F : Type) := Set F × (Set F)ᵒᵈ × (Set F)ᵒᵈ

/-- Pro tanto consideration for believing x in comparison with y. Whether
the ordinary epistemic role warrants this attribution is a separate premise. -/
def ForBelief {X : Type} (f : Frame) (a : f.Agent) (content : X ↪ f.Content)
    (against : X ↪ f.Consideration) (x y : X) : Prop :=
  f.CountsAsReason a (against y) (f.believe (content x))

/-- The selected standard. Every elementary improvement in the profile order
raises each admitted ranking. Assessability and applicability are required
on available options. Comparison with y favors x exactly when no admitted
ranking leaves y maximal within the pair. This last normative calibration
and the inclusion and direction of the criteria require independent warrant. -/
def Survey {X P I R : Type} [Preorder P] [Preorder R]
    (f : Frame) (a : f.Agent) (content : X ↪ f.Content) (against : X ↪ f.Consideration)
    (available : Set X) (profile : X → P) (rank : I → P → R) : Prop :=
  Nonempty I ∧ (∀ i p q, p ⋖ q → rank i p < rank i q) ∧
  ∀ x ∈ available, ∀ y ∈ available,
    f.assessable (content x) ∧ f.applies a (against y) (f.believe (content x)) ∧
    (f.favors a (against y) (f.believe (content x)) ↔
      ∀ i, ¬ Maximal (· ∈ ({rank i (profile x), rank i (profile y)} : Set R))
        (rank i (profile y)))

/-- Under this standard a strict dominator gets a comparative consideration,
a thin belief reason and no reverse comparison from this test. Equal profiles
get no such comparative consideration. Other grounds are left free. -/
def Licensed (f : Frame) : Prop :=
  ∀ (X P I R : Type) [PartialOrder P] [Finite P] [Preorder R]
    (a : f.Agent) (content : X ↪ f.Content) (against : X ↪ f.Consideration)
    (available : Set X) (profile : X → P) (rank : I → P → R),
    Survey f a content against available profile rank →
    DominanceReasonBridge profile available (ForBelief f a content against) ∧
    (∀ x ∈ available, ∀ y ∈ available,
      StrictlyDominates (profile x) (profile y) →
      f.Reason a (content x) ∧ ¬ ForBelief f a content against y x) ∧
    (∀ x ∈ available, ∀ y ∈ available,
      profile x = profile y → ¬ ForBelief f a content against x y)

open Foundations Foundations.Item in
/-- The original comparison with its empty bearer domain. -/
def Original (f : Frame) : Prop :=
  ∀ (I R : Type) [Preorder R] (a : f.Agent) (content : Set Item ↪ f.Content)
    (against : Set Item ↪ f.Consideration) (rank : I → Profile Item → R)
    (available : Set (Set Item)), {np} ∈ available → {ni} ∈ available → {b} ∈ available →
    (Survey f a content against available (prof rule1) rank →
      ForBelief f a content against {np} {b} ∧ ForBelief f a content against {ni} {b} ∧
      f.Reason a (content {np}) ∧ f.Reason a (content {ni}) ∧
      ¬ ForBelief f a content against {np} {ni} ∧ ¬ ForBelief f a content against {ni} {np}) ∧
    (Survey f a content against available (prof rule3) rank →
      ¬ ForBelief f a content against {np} {b} ∧ ¬ ForBelief f a content against {b} {np})

open Foundations Foundations.Item in
/-- Actual application of the original conditional comparison requires
availability and an epistemic interpretation of these particular options. -/
def OriginalApplication {I R : Type} [Preorder R] (f : Frame) (a : f.Agent)
    (content : Set Item ↪ f.Content) (against : Set Item ↪ f.Consideration)
    (available : Set (Set Item)) (rank : I → Profile Item → R) : Prop :=
  {np} ∈ available ∧ {ni} ∈ available ∧ {b} ∈ available ∧
  Survey f a content against available (prof rule1) rank

open Foundations Foundations.Item in
def OriginalRanks : Prop :=
  ∀ (R : Type) [Preorder R] (rank : Profile Item → R), StrictRanking rank →
    rank (prof rule1 {b}) < rank (prof rule1 {np}) ∧
    rank (prof rule1 {np}) = rank (prof rule1 {ni}) ∧
    rank (prof rule3 {np}) = rank (prof rule3 {b})

namespace Existence

/-- Keep the bearer (false), detector (true) and their evidence and explanatory
relations from the brute bearer control. Only the initial bearer's presence
at c varies. The two interpretations share the same token assignment. -/
def scene (lasting : Bool) : Arena Scene Bool Bool :=
  if lasting then
    let present := fun v x => x = false ∨ primitiveHolds v x
    { primitiveArena with
      ontic := { primitiveArena.ontic with ExistsAt := present }
      holds := present }
  else primitiveArena

def tokens (v : Scene) (r : Reason Bool) (t : ExistenceFact Bool) : Prop :=
  v = .a ∧ r = .circumstance false ∧ t = .fact true

/-- Both sides have detector evidence for the same actual bearer. Full
support additionally grants parity of support for the modal commitments.
The alternative withholds support for persistence across all worlds. -/
def assessment (full lasting : Bool) : Profile Bool :=
  let A := scene lasting
  profileBy A .a (fun _ => True)
    (fun x => Supported primitiveInquiry .a x ∧ (full = true ∨ lasting = false))
    (contingentOnly A .a) {true} {false}

def byOwn (lasting : Bool) : Profile Bool :=
  let A := scene lasting
  profileBy A .a (fun _ => True) (Supported primitiveInquiry .a)
    (ownCriterion (fun _ => if lasting then NecessaryFact A .a else Terminal A .a))
    {true} {false}

/-- Same existence question and downstream success. The initial bearer has
no explanation in either interpretation. -/
def Comparison : Prop :=
  (∀ i, let A := scene i
        Coherent A ∧ Contingent A .a (A.exist true) ∧
        Foundation A .a (A.exist false) (A.exist true) ∧ ¬ Explained A .a (A.exist false) ∧
        ExistenceProjectionAt A tokens .a ∧
        coverage A .a (fun _ => True) {true} {false} = {true} ∧
        primitiveInquiry.supports .a (A.exist true) (A.exist false) ∧
        (∀ v, Access A .a v → A.holds v (A.exist true) → A.holds v (A.exist false))) ∧
  NecessaryFact (scene true) .a false ∧ BruteAt (scene false) .a false ∧
  NoBruteContingentExistenceAt ⟨(scene true).ontic, tokens⟩ .a ∧
  ¬ NoBruteContingentExistenceAt ⟨(scene false).ontic, tokens⟩ .a ∧
  StrictlyDominates (assessment true true) (assessment true false) ∧
  byOwn true = byOwn false ∧
  ¬ assessment false true ≤ assessment false false ∧
  ¬ assessment false false ≤ assessment false true

/-- Numerical identity of the bearer is fixed across the two accounts.
This component of Comparison alone enters the preference inference. -/
def Advantage : Prop := StrictlyDominates (assessment true true) (assessment true false)

def Application {I R : Type} [Preorder R] (f : Frame) (a : f.Agent) (content : Bool ↪ f.Content)
    (against : Bool ↪ f.Consideration) (rank : I → Profile Bool → R) : Prop :=
  Survey f a content against Set.univ (assessment true) rank

def Verdict (f : Frame) (a : f.Agent) (content : Bool ↪ f.Content)
    (against : Bool ↪ f.Consideration) : Prop :=
  ForBelief f a content against true false ∧ f.Reason a (content true) ∧
    ¬ ForBelief f a content against false true

/-- Give priority to avoiding unsupported posits, retaining the whole
profile for ties. A second ranking gives priority to resolved questions. -/
def priority (support : Bool) (p : Profile Bool) : (Set Bool)ᵒᵈ ×ₗ Profile Bool :=
  toLex ((if support then p.2.2 else p.2.1), p)

/-- A stipulated table of epistemic attributions independent of the ranking.
Either content can be true. The subject's preference supplies no force. -/
def investigator (winner actual : Bool) : Frame where
  Agent := Unit
  Content := Bool
  Attitude := Bool
  Consideration := Bool
  Preference := Unit
  about := id
  believe := id
  beliefAbout := fun _ => rfl
  Reason := fun _ x => x = winner
  CountsAsReason := fun _ y x => x = winner ∧ y ≠ winner
  assessable := fun _ => True
  applies := fun _ _ _ => True
  favors := fun _ y x => x = winner ∧ y ≠ winner
  Holds := fun x => x = actual
  produces := fun _ _ _ => False
  rewards := fun _ _ _ => False
  force := fun _ _ _ _ => False
  actualPreference := fun _ => ()

/-- Both priority orders agree under matching support. With support withheld
they split. Priority to support alone reverses the comparative reason. -/
def Sensitivity : Prop :=
  (∀ actual, let f := investigator true actual
    OrdinaryDefinition f ∧ ConsiderationPresentation f ∧
    Application f () (.refl _) (.refl _) priority ∧
    Verdict f () (.refl _) (.refl _)) ∧
  priority false (assessment false false) < priority false (assessment false true) ∧
  priority true (assessment false true) < priority true (assessment false false) ∧
  (∀ actual, let f := investigator false actual
    OrdinaryDefinition f ∧ ConsiderationPresentation f ∧
    Survey f () (.refl _) (.refl _) Set.univ (assessment false) (fun _ : Unit => priority true) ∧
    ForBelief f () (.refl _) (.refl _) false true ∧ ¬ f.Reason () true)

end Existence
end TruthCore.Logic.FoundationPreference
