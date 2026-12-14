module

public import TruthCore.Causality.SourceForest
public import TruthCore.Explanation.AncestryEvidence
public import TruthCore.Explanation.ExistenceDesignation
public import TruthCore.Explanation.InquiryPresence

/-!
# Which exceptions could account for the whole trace?

Analyst tests for #143. Attribution deferred. The alternatives concern
starting marks in a graph of reasons for existence. Withholding a mark
does not remove an individual or change anyone's reasons.
See docs/notes/ancestry-exceptions.md.
-/

@[expose] public section

namespace TruthCore.Explanation.AncestryExceptions

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SourceForest
open TruthCore.Causality (FiniteCausalPath)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn SomeContingentExistenceAt)
open TruthCore.Explanation.AncestryEvidence (Covered OneBrute)
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceDesignation (SoundAt)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic.Regress (Graph)

variable {W B F : Type}

/-- OPEN. Name the allowed sets of exceptions in advance. No exceptions
is always allowed. One set must contain all the actual gaps. -/
def Limited (A : Arena W B F) (w : W) (c : B → Prop) (P : Set (Set B)) : Prop :=
  ∃ E ∈ insert ∅ P, Covered A w c {x | x ∉ E ∧ Contingent A w (A.exist x)}

/-- Withhold just the starting marks in E. No change of edges. -/
def survives (G : Graph B) (E : Set B) (z : B) : Prop :=
  Forced G (fun x => G.Source x ∧ x ∉ E) z

/-- OPEN. Keep the same contingent target for all the tests. The
individuals from which it gets a mark can differ between tests. -/
def Resilient (A : Arena W B F) (w : W) (c : B → Prop) (P : Set (Set B)) : Prop :=
  SomeContingentExistenceAt A w →
    ∃ z, Contingent A w (A.exist z) ∧
      (∀ y, Earlier A w y z → A.holds w (A.exist y)) ∧
      ∀ E ∈ insert ∅ P, survives (graph A w c) E z

/-- At most one exception in the selected region. Outside it even all
the existence facts can be left without eligible predecessors. -/
def single (region : Set B) : Set (Set B) := {E | (E ∩ region).Subsingleton}

/-- Restrict to contingent existence facts in the region. An arrow
between retained nodes can still go through other facts. -/
def fragment (A : Arena W B F) (w : W) (c : B → Prop) (region : Set B) :
    Graph {x // x ∈ region ∧ Contingent A w (A.exist x)} :=
  ⟨fun y x => (graph A w c).edge y.val x.val⟩

/-- The extra observation in the one-exception test. Check a structural
sufficient condition for the exception bound independently of that observation. -/
def RegionalTest : Prop :=
  (∀ (B : Type) (G : Graph B) (region : Set B) (z : B),
    (∀ E ∈ insert ∅ (single region), survives G E z) ↔
      ∃ x ∈ region, ∃ y ∈ region, x ≠ y ∧
        G.Source x ∧ FiniteCausalPath G.edge z x ∧
        G.Source y ∧ FiniteCausalPath G.edge z y) ∧
  (∀ (W B F : Type) (A : Arena W B F) (w : W) (c : B → Prop) (region : Set B),
    ((∃ b, OneBrute A w c b) → Limited A w c (single region)) ∧
    (WeaklyConnected (fragment A w c region) →
      UpstreamConfluent (fragment A w c region) → Limited A w c (single region)))

namespace Model

/-- The fork of SourceForest supplies the reasons at the selected world.
The two other worlds each contain just one individual. The first
profile keeps a at both, the second alternates between a and b. -/
def occupant (u i : Bool) : ForkNode := if u || i then .a else .b

def profile (u : Bool) : Profile (Option Bool) ForkNode where
  ontic := { frame := ⟨fun _ _ => True⟩
             ExistsAt := fun v x => match v with
               | none => True
               | some i => x = occupant u i
             Causes := fun _ _ _ => False }
  concrete := fun _ => True  -- category-constant: intended (hold eligibility fixed as the sole occupant varies)
  grounds := fun _ _ _ => False

def reason (v : Option Bool) (x y : ForkNode) := v = none ∧ fork.edge x y
def facts (u : Bool) := arenaOn (profile u) (profile u).ontic.ExistsAt id reason
def bound (u : Bool) := Limited (facts u) none (profile u).concrete (single Set.univ)

end Model

open Model in
/-- Keep the marked target and the graph fixed. Also compare with one
brute origin alone and with the original successor chain of reasons. -/
def Controls : Prop :=
  (∀ u, Coherent (facts u) ∧ Factive (facts u) ∧
    (∀ i, ∃! x, (profile u).ontic.ExistsAt (some i) x) ∧
    graph (facts u) none (profile u).concrete = fork ∧
    Contingent (facts u) none ForkNode.c ∧
    NecessarySupportHasReasonPath (profile u) none id reason ∧
    Resilient (facts u) none (profile u).concrete (single Set.univ) ∧
    ¬ ContingentExistenceHasAncestor (profile u) (profile u).ontic.ExistsAt id reason none ∧
    WeaklyConnected (fragment (facts u) none (profile u).concrete Set.univ) ∧
    (UpstreamConfluent (fragment (facts u) none (profile u).concrete Set.univ) ↔ bound u) ∧
    (bound u ↔ u = true)) ∧
  OneBrute (facts true) none (profile true).concrete .b ∧
  NecessaryActualRootAt (profile true) none ∧ ¬ NecessaryConcreteAt (profile false) none ∧
  (let V := AncestryEvidence.Example.arena false
   let c := (AncestryEvidence.Example.profile false).concrete
   Limited V false c (single Set.univ) ∧ DeterminationAt V false c ∧
   ¬ Resilient V false c (single Set.univ) ∧
   ¬ NecessaryConcreteAt (AncestryEvidence.Example.profile false) false) ∧
  (let A := Control.regress
   let c := Control.chain.concrete
   ∀ P, Limited A false c P ∧ ¬ Resilient A false c P ∧
     ¬ NecessaryConcreteAt Control.chain false)

open Model in
/-- The same decision rule throughout. Compare the consequences of
learning the exception bound with seeing the actual fork alone. -/
def Assessment : Prop :=
  (∀ (S W B F : Type) (live : Set S) (m : S → Profile W B)
      (h : S → W → F → Prop) (e : S → B → F) (r : S → W → F → F → Prop)
      (w : S → W) (P : S → Set (Set B)),
    live.Nonempty →
    (∀ s ∈ live, let A := arenaOn (m s) (h s) (e s) (r s)
      SoundAt A (w s) ∧ SomeContingentExistenceAt A (w s) ∧
      Resilient A (w s) (m s).concrete (P s) ∧
      NecessarySupportHasReasonPath (m s) (w s) (e s) (r s)) →
    AssentRequired live (fun s =>
      Limited (arenaOn (m s) (h s) (e s) (r s)) (w s) (m s).concrete (P s)) →
    AssentRequired live (fun s => NecessaryActualRootAt (m s) (w s))) ∧
  (∀ a, Permitted Set.univ bound a ∧
    Permitted Set.univ (fun u => NecessaryActualRootAt (profile u) none) a) ∧
  AssentRequired {u | bound u} (fun u => NecessaryActualRootAt (profile u) none)

end TruthCore.Explanation.AncestryExceptions
