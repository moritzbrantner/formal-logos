module

public import TruthCore.Explanation.AncestryExceptions
public import TruthCore.Results.Causality.SourceForest.Solution
public import TruthCore.Results.Explanation.AncestryEvidence.Solution
public import TruthCore.Results.Explanation.ExistenceDesignation.Solution
public import TruthCore.Results.Explanation.InquiryPresence.Solution
public import TruthCore.Results.Explanation.LocalDescent.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.AncestryExceptions

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SourceForest
open TruthCore.Causality (FiniteCausalPath)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn SomeContingentExistenceAt)
open TruthCore.Explanation.AncestryEvidence (Covered OneBrute)
open TruthCore.Explanation.AncestryExceptions
open TruthCore.Explanation.AncestryExceptions.Model
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceDesignation (SoundAt)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.Regress (Graph)

theorem ofUniversal {W B F : Type} (m : Profile W B)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (w : W) (P : Set (Set B))
    (ha : ContingentExistenceHasAncestor m h e r w) :
    Limited (arenaOn m h e r) w m.concrete P := by
  exact ⟨∅, .inl rfl, fun x hx => ha x hx.2⟩

theorem ordinary {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop) (P : Set (Set B))
    (hr : Resilient A w c P) : DeterminationAt A w c := by
  intro hi
  obtain ⟨z, hz, ht, hd⟩ := hr hi
  refine ⟨z, hz, ht, ?_⟩
  simpa [survives] using hd ∅ (.inl rfl)

/-- Auxiliary steps on individuals. The loops are bookkeeping for
withheld inputs, never additional reasons in the original arena. -/
private def steps {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (E : Set B) (_ : W) (y x : B) : Prop :=
  (graph A w c).edge y x ∨ y = x ∧ x ∈ E

private theorem collapse {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (E : Set B) (y x : B) (p : Relation.TransGen (steps A w c E w) y x) :
    steps A w c E w y x := by
  induction p with
  | single h => exact h
  | tail _ h ih =>
    rcases ih with g | ⟨rfl, _⟩
    · rcases h with e | ⟨rfl, _⟩
      · exact .inl ⟨g.1.trans e.1, g.2⟩
      · exact .inl g
    · exact h

private theorem adapt {W B F : Type} (m : Profile W B)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (w : W) (P : Set (Set B))
    (hl : Limited (arenaOn m h e r) w m.concrete P)
    (hr : Resilient (arenaOn m h e r) w m.concrete P) :
    let A := arenaOn m h e r
    ∃ E : Set B, let d := steps A w m.concrete E
      DeterminationAt (arenaOn m (fun v x => h v (e x)) id d) w m.concrete ∧
      ContingentExistenceHasAncestor m (fun v x => h v (e x)) id d w := by
  intro A
  obtain ⟨E, hE, hOut⟩ := hl
  refine ⟨E, ?_⟩
  intro d
  let G := graph A w m.concrete
  constructor
  · intro hi
    obtain ⟨z, hz, ht, hd⟩ := hr hi
    refine ⟨z, hz, ?_, ?_⟩
    · intro y p
      rcases collapse A w m.concrete E y z p with g | ⟨rfl, _⟩
      · exact ht y g.1
      · exact hz.1
    · intro S hS
      let T := G.transmission (fun x => G.Source x ∧ x ∉ E)
      have least : z ∈ T.lfp := hd E hE T.lfp T.map_lfp
      suffices T S ≤ S from T.lfp_le this least
      intro x hx
      rw [← hS]
      rcases hx with ⟨hs, ho⟩ | ⟨y, edge, hy⟩
      · left
        rintro ⟨y, p, _⟩
        rcases collapse A w m.concrete E y x p with g | hloop
        · exact hs ⟨y, g⟩
        · exact ho hloop.2
      · exact .inr ⟨y, ⟨.single (.inl edge), edge.2⟩, hy⟩
  · intro x hx
    by_cases hxe : x ∈ E
    · exact ⟨x, .single (.inr ⟨rfl, hxe⟩), .inr hx⟩
    obtain ⟨y, hy⟩ := hOut x ⟨hxe, hx⟩
    exact ⟨y, .single (.inl hy), hy.2⟩

theorem fromPresence {W B F : Type} (m : Profile W B)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (w : W) (P : Set (Set B))
    (hp : InhabitedConcreteAt m.ontic m.concrete w) (hem : ExcludedMiddle)
    (hc : Coherent (arenaOn m h e r))
    (hl : Limited (arenaOn m h e r) w m.concrete P)
    (hr : Resilient (arenaOn m h e r) w m.concrete P) :
    NecessaryConcreteAt m w := by
  obtain ⟨E, hd, ha⟩ := adapt m h e r w P hl hr
  exact InquiryPresence.fromPresence m (fun v x => h v (e x)) id
    (steps (arenaOn m h e r) w m.concrete E) w hp hem hc hd ha

theorem root {W B F : Type} (m : Profile W B)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (w : W) (P : Set (Set B))
    (hs : SoundAt (arenaOn m h e r) w)
    (hl : Limited (arenaOn m h e r) w m.concrete P)
    (hr : Resilient (arenaOn m h e r) w m.concrete P)
    (hi : SomeContingentExistenceAt (arenaOn m h e r) w)
    (hg : NecessarySupportHasReasonPath m w e r) :
    NecessaryActualRootAt m w := by
  obtain ⟨E, hd, ha⟩ := adapt m h e r w P hl hr
  refine ExistenceDesignation.actualRoot m (fun v x => h v (e x)) id
    (steps (arenaOn m h e r) w m.concrete E) w hs hd ha hi ?_
  intro x hx hn hground
  obtain ⟨y, hy, p⟩ := hg x hx hn hground
  exact ⟨y, hy, .single (.inl ⟨p, .inl hy.1⟩)⟩

theorem trace {B : Type} (G : Graph B) (E : Set B) (z : B) :
    survives G E z ↔ ∃ x, FiniteCausalPath G.edge z x ∧ G.Source x ∧ x ∉ E := by
  constructor
  · intro h
    let T := G.transmission (fun x => G.Source x ∧ x ∉ E)
    have least : z ∈ T.lfp := h T.lfp T.map_lfp
    unfold T at least
    rw [← G.grounded_eq_lfp] at least
    exact TruthCore.Results.Causality.FiniteGroundingHasSource.finiteGroundingHasSource
      B G.edge _ z least
  · rintro ⟨x, p, hx⟩ S hS
    induction p with
    | same => rw [← hS]; exact .inl hx
    | link e _ ih => rw [← hS]; exact .inr ⟨_, e, ih hx⟩

theorem regional : RegionalTest := by
  constructor
  · intro B G R z
    constructor
    · intro h
      obtain ⟨x, px, sx, hx⟩ := (trace G Rᶜ z).mp (h _ (.inr (by
        intro a ha
        exact (ha.1 ha.2).elim)))
      obtain ⟨y, py, sy, hy⟩ := (trace G (insert x Rᶜ) z).mp (h _ (.inr (by
        intro a ha b hb
        exact (ha.1.resolve_right (fun k => k ha.2)).trans
          (hb.1.resolve_right (fun k => k hb.2)).symm)))
      exact ⟨x, Classical.byContradiction hx, y,
        Classical.byContradiction fun k => hy (.inr k), fun e => hy (.inl e.symm),
        sx, px, sy, py⟩
    · rintro ⟨x, hx, y, hy, ne, sx, px, sy, py⟩ E hE
      apply (trace G E z).mpr
      by_cases he : x ∈ E
      · refine ⟨y, py, sy, fun hf => ne ?_⟩
        rcases hE with rfl | k
        · exact he.elim
        · exact k ⟨he, hx⟩ ⟨hf, hy⟩
      · exact ⟨x, px, sx, he⟩
  · intro W B F A w c R
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨{b}, .inr (fun _ hx _ hy => hx.1.trans hy.1.symm),
        fun x hx => hb.2 x hx⟩
    · intro connected joins
      let G := graph A w c
      let E := {x | Contingent A w (A.exist x) ∧ G.Source x}
      let H := fragment A w c R
      have one := TruthCore.Results.Causality.SourceForest.atMostOne_of_confluent H connected joins
      refine ⟨E, .inr ?_, ?_⟩
      · intro x hx y hy
        exact congrArg Subtype.val
          (one ⟨x, hx.2, hx.1.1⟩ ⟨y, hy.2, hy.1.1⟩
            (fun ⟨a, ha⟩ => hx.1.2 ⟨a.val, ha⟩) (fun ⟨a, ha⟩ => hy.1.2 ⟨a.val, ha⟩))
      · intro x hx
        exact Classical.byContradiction fun hn => hx.1 ⟨hx.2, hn⟩

private theorem forkGraph (u : Bool) : graph (facts u) none (profile u).concrete = fork := by
  have eq : (graph (facts u) none (profile u).concrete).edge = fork.edge := by
    funext x y
    apply propext
    constructor
    · rintro ⟨p, _⟩
      change Relation.TransGen (reason none) x y at p
      induction p with
      | single h => exact h.2
      | tail _ h ih =>
        rw [ih.2] at h
        exact h.2.1.elim ForkNode.noConfusion ForkNode.noConfusion
    · exact fun h => ⟨.single ⟨rfl, h⟩, .inl trivial⟩
  exact congrArg Graph.mk eq

private theorem target (u : Bool) : Contingent (facts u) none ForkNode.c :=
  ⟨trivial, some true, trivial, by cases u <;> exact ForkNode.noConfusion⟩

private theorem neverA (h : Contingent (facts true) none ForkNode.a) : False := by
  obtain ⟨v, _, hn⟩ := h.2
  apply hn
  cases v with
  | none => trivial
  | some i => rfl

private theorem onlyB : OneBrute (facts true) none (profile true).concrete .b := by
  refine ⟨⟨⟨trivial, some true, trivial, ForkNode.noConfusion⟩, ?_⟩, ?_⟩
  · rintro ⟨_, _, _, h⟩
    exact ForkNode.noConfusion h
  · rintro x ⟨hx, h⟩
    cases x with
    | a => exact (neverA h).elim
    | b => exact (hx rfl).elim
    | c => exact ⟨.b, .single ⟨rfl, .inr rfl, rfl⟩, .inl trivial⟩

private theorem noWitness : ¬ NecessaryConcreteAt (profile false) none := by
  rintro ⟨x, _, _, h⟩
  have ha : x = .a := h (some true) trivial
  have hb : x = .b := h (some false) trivial
  exact ForkNode.noConfusion (ha.symm.trans hb)

private theorem test (u : Bool) : Resilient (facts u) none (profile u).concrete (single Set.univ) := by
  intro _
  refine ⟨.c, target u, fun _ _ => trivial, ?_⟩
  rw [forkGraph, regional.1]
  obtain ⟨_, _, _, _, sa, sb, ne⟩ := TruthCore.Results.Causality.SourceForest.controls.1
  exact ⟨.a, trivial, .b, trivial, ne, sa, .link ⟨.inl rfl, rfl⟩ (.same _),
    sb, .link ⟨.inr rfl, rfl⟩ (.same _)⟩

private theorem boundTest (u : Bool) : bound u ↔ u = true := by
  cases u with
  | true => exact ⟨fun _ => rfl, fun _ => (regional.2 _ _ _ _ _ _ _).1 ⟨.b, onlyB⟩⟩
  | false =>
    refine ⟨fun h => False.elim (noWitness ?_), Bool.noConfusion⟩
    exact fromPresence (profile false) (profile false).ontic.ExistsAt id reason none _
      ⟨.c, trivial, trivial⟩ Classical.em (fun _ _ => Iff.rfl) h (test false)

private theorem connected (u : Bool) :
    WeaklyConnected (fragment (facts u) none (profile u).concrete Set.univ) := by
  let G := fragment (facts u) none (profile u).concrete Set.univ
  let z : {x // x ∈ (Set.univ : Set ForkNode) ∧ Contingent (facts u) none x} :=
    ⟨.c, trivial, target u⟩
  have step : ∀ x, Relation.EqvGen G.edge x z := by
    rintro ⟨x, hx⟩
    cases x with
    | a => exact .rel _ _ ⟨.single ⟨rfl, .inl rfl, rfl⟩, .inl trivial⟩
    | b => exact .rel _ _ ⟨.single ⟨rfl, .inr rfl, rfl⟩, .inl trivial⟩
    | c => exact .refl _
  exact fun x y => .trans _ _ _ (step x) (.symm _ _ (step y))

private theorem joins (u : Bool) :
    UpstreamConfluent (fragment (facts u) none (profile u).concrete Set.univ) ↔ bound u := by
  refine ⟨(regional.2 _ _ _ _ _ _ _).2 (connected u), ?_⟩
  intro hb
  obtain rfl := (boundTest u).mp hb
  apply TruthCore.Results.Causality.SourceForest.confluent_of_uniquePredecessor
  have fromB : ∀ x y, (fragment (facts true) none (profile true).concrete Set.univ).edge x y →
      x.val = .b := by
    intro x y g
    change (graph (facts true) none (profile true).concrete).edge x.val y.val at g
    rw [forkGraph] at g
    exact g.1.resolve_left fun he => neverA (he ▸ x.property.2)
  intro x y z hx hy
  exact Subtype.ext ((fromB x z hx).trans (fromB y z hy).symm)

theorem controls : Controls := by
  refine ⟨?_, onlyB, ?_, noWitness, ?_, ?_⟩
  · intro u
    refine ⟨fun _ _ => Iff.rfl, ?_, fun i => ⟨occupant u i, rfl, fun _ hx => hx⟩,
      forkGraph u, target u, ?_, test u, ?_, connected u, joins u, boundTest u⟩
    · rintro v x y ⟨rfl, _⟩
      exact ⟨trivial, trivial⟩
    · rintro _ _ _ ⟨_, _, _, h⟩
      exact h.elim
    · intro ha
      obtain ⟨y, p, k⟩ := ha .b ⟨trivial, some true, trivial,
        by cases u <;> exact ForkNode.noConfusion⟩
      have g : (graph (facts u) none (profile u).concrete).edge y .b := ⟨p, k⟩
      rw [forkGraph] at g
      exact ForkNode.noConfusion g.2
  · refine root (profile true) (profile true).ontic.ExistsAt id reason none _
      (fun _ _ _ hx => hx) ((boundTest true).mpr rfl) (test true) ⟨.c, target true⟩ ?_
    rintro _ _ _ ⟨_, _, _, h⟩
    exact h.elim
  · intro V c
    obtain ⟨all, _, _, only, hn, _⟩ := AncestryEvidence.controls
    obtain ⟨hc, hw, _, _, _⟩ := all false
    have hl := (regional.2 _ _ _ V false c Set.univ).1 ⟨_, only⟩
    refine ⟨hl, ContributionDescent.ofLocal _ _ _ (LocalDescent.ofGlobal _ _ hw), ?_, hn⟩
    exact fun hr => hn (fromPresence (TruthCore.Explanation.AncestryEvidence.Example.profile false)
      V.holds id V.explains false _ ⟨1, trivial, .inr ⟨Nat.zero_lt_one, rfl⟩⟩
      Classical.em hc hl hr)
  · intro A c P
    obtain ⟨_, _, _, _, ha, _, _, _, _, hd, hn⟩ := ContributionDescent.checks.2.2
    exact ⟨ofUniversal _ _ _ _ _ P ha, fun hr => hd (ordinary A false c P hr), hn⟩

theorem assessment : Assessment := by
  have hb := (boundTest true).mpr rfl
  have hno : ¬ bound false := fun h => Bool.false_ne_true ((boundTest false).mp h)
  have yes := controls.2.2.1
  have no : ¬ NecessaryActualRootAt (profile false) none := by
    rintro ⟨x, h, hn⟩
    exact noWitness ⟨x, h.1.1, h.1.2, hn⟩
  obtain ⟨criterion, mixed, _⟩ := InquiryPresence.inquiry
  refine ⟨?_, ?_, ?_⟩
  · intro S W B F live m h e r w P ne all assent
    refine (criterion S live _ ne).mpr ?_
    intro s hs
    obtain ⟨sound, hi, hr, hg⟩ := all s hs
    exact root (m s) (h s) (e s) (r s) (w s) (P s) sound
      ((criterion S live _ ne).mp assent s hs) hr hi hg
  · intro a
    exact ⟨mixed _ Set.univ bound ⟨true, trivial, hb⟩ ⟨false, trivial, hno⟩ a,
      mixed _ Set.univ (fun u => NecessaryActualRootAt (profile u) none)
        ⟨true, trivial, yes⟩ ⟨false, trivial, no⟩ a⟩
  · refine (criterion Bool _ _ ⟨true, hb⟩).mpr ?_
    intro u hu
    obtain rfl := (boundTest u).mp hu
    exact yes

end TruthCore.Results.Explanation.AncestryExceptions
