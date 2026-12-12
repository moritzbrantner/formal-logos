module

public import TruthCore.Results.Explanation.AncestryExceptions.Solution
public import TruthCore.Results.Explanation.AncestryDifference.Solution
public import TruthCore.Results.Explanation.EndpointLoss.Applications

/-!
When does identifying a contributor count against an exception bound?
Analyst applications for #143. Attribution deferred.
-/

@[expose] public section

namespace TruthCore.Results.Explanation.AncestryExceptions

open TruthCore.Causality (FiniteCausalPath)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.SourceForest
open TruthCore.Explanation.AbstractValueFoundation (SomeContingentExistenceAt)
open TruthCore.Explanation.AncestryExceptions
open TruthCore.Explanation.AncestryExceptions.Model
open TruthCore.Explanation.ContributionDescent (graph)
open TruthCore.Explanation.EndpointLoss (Fits losses)
open TruthCore.Explanation.InquiryPresence (AssentRequired)
open TruthCore.Explanation.PSRStrength

/-- With any allowed family of exceptions, some start for the tested
target escapes identification by losses. The reason is already visible
at the level of facts, before any move to concrete necessity. -/
theorem missedStart {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (P : Set (Set B)) (limited : Limited A w c P) (survival : Resilient A w c P)
    (start : SomeContingentExistenceAt A w) :
    let G := graph A w c
    ∃ z x, Contingent A w (A.exist z) ∧ G.Source x ∧ FiniteCausalPath G.edge z x ∧
      ¬ Contingent A w (A.exist x) ∧
      ∀ test candidate, let h := losses A w test candidate
        Fits h (A.explains w) → ¬ Supply h (· = A.exist x) (A.exist z) := by
  intro G
  obtain ⟨E, hE, cov⟩ := limited
  obtain ⟨z, hz, _, mark⟩ := survival start
  obtain ⟨x, path, source, out⟩ := (trace G E z).mp (mark E hE)
  have fixed : ¬ Contingent A w (A.exist x) := fun h => source (cov x ⟨out, h⟩)
  refine ⟨z, x, hz, source, path, fixed, ?_⟩
  intro test candidate h fit traceable
  have ne : A.exist x ≠ A.exist z := fun e => fixed (e.symm ▸ hz)
  exact fixed (EndpointLoss.endpoint _ _ _ A w test candidate c x z ne fit traceable).2.1

/-- If two distinct regional sources are traced by fitting losses,
the single-exception premise fails. There may be other sources, and
the two tests need not lose their inputs in the same world. -/
theorem againstLimit {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (R : Set B) (x y : B) (ne : x ≠ y) (hx : x ∈ R) (hy : y ∈ R)
    (sx : (graph A w c).Source x) (sy : (graph A w c).Source y)
    (identified : ∀ a, a = x ∨ a = y → ∃ z test candidate,
      A.exist a ≠ A.exist z ∧ Fits (losses A w test candidate) (A.explains w) ∧
      Supply (losses A w test candidate) (· = A.exist a) (A.exist z)) :
    ¬ Limited A w c (single R) := by
  rintro ⟨E, hE, cover⟩
  have inside (a : B) (selected : a = x ∨ a = y) (source : (graph A w c).Source a) :
      a ∈ E := by
    obtain ⟨z, test, candidate, different, fit, result⟩ := identified a selected
    have varies := (EndpointLoss.endpoint _ _ _ A w test candidate c a z
      different fit result).2.1
    exact Classical.byContradiction fun out => source (cover a ⟨out, varies⟩)
  have ex := inside x (.inl rfl) sx
  have ey := inside y (.inr rfl) sy
  rcases hE with rfl | small
  · exact ex
  · exact ne (small ⟨ex, hx⟩ ⟨ey, hy⟩)

/-- Keep the arrows into c and the two starting points fixed. Look at
which of a and b disappears on each loss of c. Each can be singled
out precisely in the assignment with two contingent starts. -/
theorem forkTest :
    let h := fun u => losses (facts u) none (fun _ x => x = .c) fork.edge
    let both := {u | ∀ x : ForkNode, fork.Source x → Supply (h u) (· = x) .c}
    (∀ u, Fits (h u) (reason none) ∧ (u ∈ both ↔ ¬ bound u)) ∧
    both.Nonempty ∧ AssentRequired both (fun u => ¬ bound u) ∧
    AssentRequired both (fun u => ¬ NecessaryConcreteAt (profile u) none) := by
  intro h both
  have fit (u : Bool) : Fits (h u) (reason none) := by
    rintro ⟨v,x⟩ ⟨_, hx, _, lost⟩
    change x = .c at hx
    subst x
    cases v with
    | none => exact (lost trivial).elim
    | some i =>
      cases u <;> cases i
      · exact ⟨.a, ⟨⟨.inl rfl, rfl⟩, trivial, by change ForkNode.a ≠ .b; decide⟩, rfl, .inl rfl, rfl⟩
      all_goals exact ⟨.b, ⟨⟨.inr rfl, rfl⟩, trivial, by change ForkNode.b ≠ .a; decide⟩, rfl, .inr rfl, rfl⟩
  have traces : false ∈ both := by
    intro x source
    cases x with
    | a =>
      refine Supply.joint (h := h false) (intrinsic := (· = .a)) (some false, .c)
        ⟨trivial, rfl, trivial, by change ForkNode.c ≠ .b; decide⟩ ?_
      rintro p ⟨⟨hp, _⟩, _, lost⟩
      rcases hp with rfl | rfl
      · exact .intrinsic _ rfl
      · exact (lost rfl).elim
    | b =>
      refine Supply.joint (h := h false) (intrinsic := (· = .b)) (some true, .c)
        ⟨trivial, rfl, trivial, by change ForkNode.c ≠ .a; decide⟩ ?_
      rintro p ⟨⟨hp, _⟩, _, lost⟩
      rcases hp with rfl | rfl
      · exact (lost rfl).elim
      · exact .intrinsic _ rfl
    | c => exact (source ⟨.a, .inl rfl, rfl⟩).elim
  have missing : true ∉ both := by
    intro all
    have a : fork.Source .a := by simp [TruthCore.Logic.Regress.Graph.Source, fork]
    have cont := (EndpointLoss.endpoint _ _ _ (facts true) none (fun _ x => x = .c)
      fork.edge (profile true).concrete .a .c (by decide) (fit true) (all .a a)).2.1
    obtain ⟨v, _, gone⟩ := cont.2
    cases v with
    | none => exact gone trivial
    | some i => exact gone rfl
  have eq (u : Bool) : u ∈ both ↔ ¬ bound u := by
    rw [(controls.1 u).2.2.2.2.2.2.2.2.2.2]
    cases u <;> simp [traces, missing]
  have ne : both.Nonempty := ⟨false, traces⟩
  refine ⟨fun u => ⟨fit u, eq u⟩, ne,
    (InquiryPresence.inquiry.1 _ _ _ ne).mpr (fun u => (eq u).mp),
    (InquiryPresence.inquiry.1 _ _ _ ne).mpr ?_⟩
  rintro (_ | _) hu
  · exact controls.2.2.2.1
  · exact (missing hu).elim

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn)
open TruthCore.Explanation.AncestryDifference (SourcesOutside)
open TruthCore.Explanation.AncestryEvidence (Covered)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)

/-- With one permitted exception anywhere in the region, each individual
can be exempted separately. Checking the union of possible exemptions is
therefore as demanding as universal ancestry itself. -/
theorem everyCandidate {W B F : Type} (m : Profile W B) (w : W)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (R : Set B) :
    let A := arenaOn m h e r
    Covered A w m.concrete {x | x ∈ ⋃₀ single R ∧ Contingent A w (e x)} ↔
      ContingentExistenceHasAncestor m h e r w := by
  intro A
  constructor
  · intro cover x hx
    have allowed : {x} ∈ single R :=
      fun _ ha _ hb => (Set.mem_singleton_iff.mp ha.1).trans (Set.mem_singleton_iff.mp hb.1).symm
    exact cover x ⟨⟨{x}, allowed, rfl⟩, hx⟩
  · exact fun all x hx => all x hx.2

/-- If any nonempty removal is allowed, an escaping path for that
removal also supplies the target before removal. -/
theorem nonemptyRemoval {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop)
    (P : Set (Set B)) (some : ∃ E ∈ P, E.Nonempty) :
    Resilient A w c P ↔ SourcesOutside A w c P := by
  rw [AncestryDifference.transmission]
  refine ⟨And.right, fun paths => ⟨?_, paths⟩⟩
  intro start
  obtain ⟨E, hE, inhabited⟩ := some
  obtain ⟨z, hz, earlier, escape⟩ := paths start
  obtain ⟨x, ⟨path, source⟩, _⟩ := Set.not_subset.mp (escape E hE inhabited)
  refine ⟨z, hz, earlier, ?_⟩
  have full := (trace (graph A w c) ∅ z).mpr ⟨x, path, source, Set.notMem_empty _⟩
  simpa [survives] using full

end TruthCore.Results.Explanation.AncestryExceptions
