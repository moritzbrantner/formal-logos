module

public import TruthCore.Causality.CompactAncestry
public import TruthCore.Results.Causality.ClosedGroundingRoots.Solution
public import TruthCore.Results.Causality.GroundedOccupantRegress.Solution

@[expose] public section

namespace TruthCore.Results.Causality.CompactAncestry
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround GroundAncestor)
open TruthCore.Causality.ConcreteExistentialSupply (graph)
open TruthCore.Causality.SelectedAncestry (Cone)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess RootAccess)
open TruthCore.Causality.GroundedOccupantRegress
open TruthCore.Causality.CompactAncestry
open TruthCore.Ontology.Spatiotemporal (Frame)

private theorem liftPath {W B : Type} {m : Profile W B} {w : W} {a b : B}
    (p : GroundAncestor m w a b) (ha : ActualConcrete m w a) (hb : ActualConcrete m w b) :
    Relation.ReflTransGen (graph m w).edge ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .tail (ih ⟨e.1, e.2.1⟩) e.2.2

private theorem extendAccess {W B : Type} {m : Profile W B} {w : W} {a b : B}
    (p : GroundAncestor m w a b) (ha : ActualRoot m w a) (hb : ActualConcrete m w b) :
    RootAccess m w b := by
  induction p with
  | refl => exact .root ha
  | tail _ e ih => exact .step (ih ⟨e.1, e.2.1⟩) hb e

theorem access {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace B)
    (hCompact : CompactPopulation m w T) (hClosed : ClosedCones m w T)
    (hAcyclic : ActualConcreteGroundingAcyclicAt m w) : UniversalRootAccess m w := by
  let := T
  let C := fun b => {a | Cone m w b a}
  let S := {s : Set B | ∃ b, ActualConcrete m w b ∧ s = C b}
  have self : ∀ b, ActualConcrete m w b → b ∈ C b := fun _ h => ⟨h, .refl⟩
  have nest {x y : B} (h : x ∈ C y) : C x ⊆ C y :=
    fun _ hz => ⟨hz.1, Relation.ReflTransGen.trans hz.2 h.2⟩
  intro b hb
  obtain ⟨s, sub, hmin⟩ := zorn_superset_nonempty S (by
    rintro c hc chain ⟨u, hu⟩
    let : Nonempty c := ⟨⟨u, hu⟩⟩
    have closed : ∀ t ∈ c, IsClosed t := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := hc ht
      exact hClosed x hx
    have nonempty : ∀ t ∈ c, Set.Nonempty t := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := hc ht
      exact ⟨x, self x hx⟩
    have compact : ∀ t ∈ c, IsCompact t := by
      intro t ht
      obtain ⟨x, _, rfl⟩ := hc ht
      exact IsCompact.of_isClosed_subset hCompact (closed _ ht) (fun _ hz => hz.1)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (show IsChain (· ⊇ ·) c from chain.symm).directedOn nonempty compact closed
    have present : ActualConcrete m w x := by
      obtain ⟨y, _, rfl⟩ := hc hu
      exact (show x ∈ C y from Set.mem_sInter.mp hx _ hu).1
    refine ⟨C x, ⟨x, present, rfl⟩, ?_⟩
    intro t ht
    obtain ⟨y, _, rfl⟩ := hc ht
    exact nest (Set.mem_sInter.mp hx _ ht)) (C b) ⟨b, hb, rfl⟩
  obtain ⟨r, hr, rfl⟩ := hmin.1
  refine extendAccess (sub (self r hr)).2 ⟨hr, ?_⟩ hb
  intro y e
  have hy : ActualConcrete m w y := ⟨e.1, e.2.1⟩
  have back : C r ⊆ C y :=
    hmin.2 (show C y ∈ S from ⟨y, hy, rfl⟩) (nest ⟨hy, .single e⟩)
  exact hAcyclic ⟨r, hr⟩ (.tail' (liftPath (back (self r hr)).2 hr hy) e.2.2)

theorem unlocated {W B : Type} (m : Profile W B) (w : W) (F : Frame B)
    (x : {b // ActualConcrete m w b}) (hAccess : UniversalRootAccess m w)
    (hCoverage : LocatedActualConcreteGroundedAt m w F) : UnlocatedRootPath m w F x := by
  have path {b : B} (h : RootAccess m w b) :
      ∀ hb : ActualConcrete m w b, UnlocatedRootPath m w F ⟨b, hb⟩ := by
    induction h with
    | root hr =>
      intro hb
      refine ⟨⟨_, hb⟩, .same _, hr, ?_⟩
      intro hloc
      obtain ⟨y, hy⟩ := hCoverage _ hb hloc
      exact hr.2 y hy
    | @step y z _ _ e ih =>
      intro _
      obtain ⟨s, p, hr⟩ := ih ⟨e.1, e.2.1⟩
      have hEdge : (graph m w).edge ⟨y, e.1, e.2.1⟩ ⟨z, by assumption⟩ := e.2.2
      exact ⟨s, .link hEdge p, hr⟩
  exact path (hAccess x.val x.property) x.property

open TruthCore.Causality.ClosedGroundingRoots.Control

theorem limitTest : LimitTest := by
  let T : TopologicalSpace (Option Nat) := inferInstanceAs (TopologicalSpace (OnePoint Nat))
  have compact : CompactPopulation limitGrounder () T := by
    unfold CompactPopulation
    rw [show {x | ActualConcrete limitGrounder () x} = Set.univ from Set.eq_univ_of_forall (fun _ => ⟨trivial, trivial⟩)]
    exact isCompact_univ (X := OnePoint Nat)
  have closed : ClosedCones limitGrounder () T := by
    intro b _
    have mem : Cone limitGrounder () b none := by
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      cases b with
      | none => exact .refl
      | some n => exact .single ⟨trivial, trivial, Or.inl ⟨rfl, nofun⟩⟩
    exact (OnePoint.isClosed_iff_of_mem (X := Nat)
      (s := {a | Cone limitGrounder () b a}) mem).mpr (isClosed_discrete _)
  have acyclic : ActualConcreteGroundingAcyclicAt limitGrounder () := by
    have strict {x y} (p : Relation.TransGen (graph limitGrounder ()).edge x y) :
        limitGrade () x.val y.val := by
      induction p with
      | single e =>
        rcases e with h | ⟨n, hn, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨_, _, hn, hm, Nat.lt_succ_self _⟩
      | tail _ e ih =>
        rcases e with ⟨h, _⟩ | ⟨k, hk, hz⟩
        · rcases ih with ⟨_, hn⟩ | ⟨_, _, _, hy, _⟩
          · exact absurd h hn
          · cases h.symm.trans hy
        · rcases ih with ⟨hx, _⟩ | ⟨n, j, hx, hy, lt⟩
          · exact Or.inl ⟨hx, by rw [hz]; nofun⟩
          · obtain rfl := Option.some.inj (hy.symm.trans hk)
            exact Or.inr ⟨n, k, hx, hz, Nat.lt_trans (Nat.lt_succ_self k) lt⟩
    intro x h
    rcases strict h with ⟨hx, hn⟩ | ⟨n, k, hn, hk, lt⟩
    · exact hn hx
    · exact (Nat.ne_of_lt lt) (Option.some.inj (hk.symm.trans hn))
  exact ⟨compact, closed, acyclic, access _ _ T compact closed acyclic,
    ClosedGroundingRoots.limitGrounderControl⟩

theorem successorTest : SuccessorTest := by
  have h := GroundedOccupantRegress.successorControl
  have hn : ¬ UniversalRootAccess successorProfile () := by
    intro ha
    have p := unlocated _ _ _ ⟨0, trivial, trivial⟩ ha h.2.1
    exact GroundedOccupantRegress.concreteNaturalismFails_of_unlocatedRoot _ _ _ _ p h.1
  refine ⟨h, hn, ?_, ?_, fun T ⟨hc, hf⟩ => hn (access _ _ T hc hf h.2.2.1)⟩
  · let : TopologicalSpace Nat := ⊥
    exact fun _ _ => isClosed_discrete _
  · let : TopologicalSpace Nat := ⊤
    unfold CompactPopulation
    rw [show {x | ActualConcrete successorProfile () x} = Set.univ from Set.eq_univ_of_forall (fun _ => ⟨trivial, trivial⟩)]
    exact isCompact_univ (X := Nat)

end TruthCore.Results.Causality.CompactAncestry
