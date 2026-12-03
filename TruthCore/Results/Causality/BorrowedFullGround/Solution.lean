module

public import TruthCore.Causality.BorrowedFullGround
public import TruthCore.Results.Modern.Fine.InfiniteDescent.Solution

@[expose] public section

namespace TruthCore.Results.Causality.BorrowedFullGround

open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply Trap)
open TruthCore.Causality.BorrowedRegionEntry
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.ProductiveDeletion (withoutInputs)
open TruthCore.Explanation.ExplanatoryClosure (allMembers FullSupply)
open TruthCore.Results.Causality.DerivativeJointPower (trap_obstruction)
open TruthCore.Results.Modern.Fine.StrictGroundAcyclic (strictIrrefl)
open TruthCore.Results.Modern.Fine.InfiniteDescent (HoldsAtRank holdsAtRank_of_derivable)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessarySupportCoverage (NoNecessaryConcreteSelfSupport)
open TruthCore.Explanation.ExistenceIngredient (Fact positive)

/-- Borrowed strict input. At a necessary self-edge the selected supporting
fact strictly grounds the bearer's positive existence while that existence
weakly grounds it; PLG transitivity `(≼/≺)` then makes the existence a strict
ground of itself, which a consistent presentation excludes. -/
theorem selfSupportBanOfBorrowedSource {W B O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (hCons : PresentationsConsistent S)
    (hStrict : SelfEdgeSourceStrict m w S source)
    (hBorrow : SelfEdgeSourceBorrows m w S source) :
    NoNecessaryConcreteSelfSupport m w := by
  rintro ⟨a, v, hc, hn, hv, hg⟩
  exact strictIrrefl (hCons v) (positive a)
    (Derivable.transWeakStrict (hBorrow a v hc hn hv hg) (hStrict a v hc hn hv hg))

/-- Borrowed region. At a necessary self-edge the presentation derives a
strict full ground of the bearer's positive existence from admissible inputs,
but the facts obtaining partly in virtue of that existence have no independent
entry. By the full-supply characterization and the first-entry lemma, a strict
full ground needs such an entry; so no such self-edge exists. -/
theorem selfSupportBanOfBorrowedRegion {W B O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (I : W → Fact B O → Prop)
    (hCons : PresentationsConsistent S)
    (hFull : SelfEdgeStrictFullGround m w S I)
    (hNoEntry : SelfEdgeNoIndependentEntry m w S I) :
    NoNecessaryConcreteSelfSupport m w := by
  rintro ⟨a, v, hc, hn, hv, hg⟩
  exact noStrictFullGroundOfNoEntry (hCons v) (I v) (positive a)
    (hNoEntry a v hc hn hv hg) (hFull a v hc hn hv hg)

/-- Companion: in the generic `Supply` calculus a fixed region can lack an
independent entry without being a trap (the converse direction is
`noEntryOfTrap`). -/
theorem noEntryControl : Control.NoEntryControl := by
  refine ⟨?_, ?_⟩
  · intro ht
    obtain ⟨u, hu, huD⟩ := ht.2 () trivial rfl
    rw [Set.mem_singleton_iff.mp hu] at huD
    exact Bool.noConfusion (Set.mem_singleton_iff.mp huD)
  · intro d hd hs
    rw [Set.mem_singleton_iff.mp hd] at hs
    cases hs with
    | intrinsic _ hi => exact hi
    | joint g hg hm =>
      have hf := hm false rfl
      cases hf with
      | intrinsic _ hi => exact hi

namespace Control

open TruthCore.Causality.BorrowedFullGround.Control
open Label

private def rank : Label → Nat
  | .s => 0
  | .f => 0
  | .a => 1
  | .b => 1
  | .c => 1

private theorem consistent_of_rank {S : Set (Sequent Label)}
    (hS : ∀ x ∈ S, HoldsAtRank rank x) : Consistent S :=
  ⟨strictPartial a a, fun h => lt_irrefl _ (holdsAtRank_of_derivable rank hS h)⟩

private theorem not_strict_of_rank {S : Set (Sequent Label)}
    (hS : ∀ x ∈ S, HoldsAtRank rank x) {x y : Label} (hxy : rank y ≤ rank x) :
    ¬ StrictlyGrounds S x y :=
  fun h => absurd (holdsAtRank_of_derivable rank hS h) (Nat.not_lt.mpr hxy)

private theorem mixed_rank : ∀ x ∈ mixed, HoldsAtRank rank x := by
  rintro x (rfl | rfl)
  · rintro y (rfl | rfl) <;> decide
  · show rank _ < rank _; decide

private theorem mixedRepaired_rank : ∀ x ∈ mixedRepaired, HoldsAtRank rank x := by
  rintro x (rfl | rfl | rfl)
  · rintro y (rfl | rfl) <;> decide
  · show rank _ < rank _; decide
  · rintro y rfl; decide

private theorem indirect_rank : ∀ x ∈ indirect, HoldsAtRank rank x := by
  rintro x (rfl | rfl | rfl)
  · show rank _ < rank _; decide
  · rintro y (rfl | rfl) <;> decide
  · rintro y rfl; decide

private theorem indirectRepaired_rank : ∀ x ∈ indirectRepaired, HoldsAtRank rank x := by
  rintro x (rfl | rfl | rfl | rfl)
  · show rank _ < rank _; decide
  · rintro y (rfl | rfl) <;> decide
  · rintro y rfl; decide
  · rintro y rfl; decide

private theorem entryOnly_rank : ∀ x ∈ entryOnly, HoldsAtRank rank x := by
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · show rank _ < rank _; decide
  · rintro y rfl; decide
  · rintro y (rfl | rfl) <;> decide
  · rintro y rfl; decide
  · rintro y rfl; decide

/-- Admitted full records of a presentation listed by their sequents. -/
private theorem record_cases {S : Set (Sequent Label)} {g : Set Label × Label}
    (hg : (fullRecords S).admitted g) : weakFull g.1 g.2 ∈ S ∨ strictFull g.1 g.2 ∈ S := hg

theorem mixedControl : Consistent mixed ∧
    ¬ ∃ Δ : Set Label, a ∉ Δ ∧ Derivable mixed (weakFull Δ a) := by
  refine ⟨consistent_of_rank mixed_rank, ?_⟩
  rintro ⟨Δ, hΔ, hd⟩
  have hs := fullSupply_of_weakFull (consistent_of_rank mixed_rank) (fun x => x ≠ a)
    (fun x hx hxa => hΔ (hxa ▸ hx)) hd
  refine trap_obstruction _ _ {a} ⟨?_, ?_⟩ a rfl hs
  · intro x hx hne
    exact hne hx
  · rintro ⟨Γ, y⟩ hg hy
    change y = a at hy
    subst hy
    rcases record_cases hg with h | h
    · rcases h with h | h
      · injection h with hΓ _
        exact ⟨a, Or.inl (show a ∈ Γ by rw [show Γ = {f, a} from hΓ]; exact Or.inr rfl), rfl⟩
      · cases h
    · rcases h with h | h <;> cases h

theorem mixedRepairedControl : Consistent mixedRepaired ∧
    weakFull {f, a} a ∈ mixedRepaired ∧ Derivable mixedRepaired (strictFull {f} a) :=
  ⟨consistent_of_rank mixedRepaired_rank, Or.inl rfl,
    Derivable.assumption (Or.inr (Or.inr rfl))⟩

/-- Every initial full record whose consequent borrows `a` retains a borrowed member. -/
theorem indirectNoEntry : NoIndependentEntry indirect anyInput a := by
  have hc := consistent_of_rank indirect_rank
  have hb : b ∈ BorrowedRegion indirect a :=
    Derivable.subsumptionWeakFullPartial (Derivable.assumption (Or.inr (Or.inr rfl))) rfl
  refine noIndependentEntryOfRetained hc anyInput a ?_
  rintro ⟨Γ, y⟩ hg _
  rcases record_cases hg with h | h
  · rcases h with h | h | h
    · cases h
    · injection h with hΓ hy
      exact ⟨b, show b ∈ Γ by rw [show Γ = {f, b} from hΓ]; exact Or.inr rfl, hb⟩
    · injection h with hΓ hy
      exact ⟨a, show a ∈ Γ by rw [show Γ = {a} from hΓ]; rfl, mem_borrowedRegion_self indirect a⟩
  · rcases h with h | h | h <;> cases h

theorem indirectControl : Consistent indirect ∧
    (∀ Δ, weakFull Δ a ∈ indirect → a ∉ Δ) ∧
    NoIndependentEntry indirect anyInput a ∧
    ¬ ∃ Δ : Set Label, Derivable indirect (strictFull Δ a) := by
  have hc := consistent_of_rank indirect_rank
  refine ⟨hc, ?_, indirectNoEntry, ?_⟩
  · intro Δ h ha
    rcases h with h | h | h
    · cases h
    · injection h with hΔ
      rw [hΔ] at ha
      rcases ha with ha | ha <;> cases ha
    · injection h with _ hy
      cases hy
  · rintro ⟨Δ, hd⟩
    exact noStrictFullGroundOfNoEntry hc anyInput a indirectNoEntry
      ⟨Δ, fun _ _ => trivial, hd⟩

theorem indirectRepairedControl : Consistent indirectRepaired ∧
    Derivable indirectRepaired (strictFull {f} a) := by
  refine ⟨consistent_of_rank indirectRepaired_rank, ?_⟩
  have outer : Derivable indirectRepaired
      (weakFull (Set.range (fun i : Bool => if i then f else b)) a) := by
    have hr : Set.range (fun i : Bool => if i then f else b) = {f, b} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        cases i
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
    rw [hr]
    exact Derivable.assumption (Or.inr (Or.inl rfl))
  have inner : ∀ i : Bool, Derivable indirectRepaired
      (weakFull ({f} : Set Label) (if i then f else b)) := by
    intro i
    cases i
    · exact Derivable.assumption (Or.inr (Or.inr (Or.inr rfl)))
    · exact Derivable.identity f
  have cut := Derivable.cut (fun i : Bool => if i then f else b)
    (fun _ => ({f} : Set Label)) inner outer
  have hu : (⋃ _ : Bool, ({f} : Set Label)) = {f} := Set.iUnion_const _
  rw [hu] at cut
  refine Derivable.reverseSubsumption cut ?_
  rintro x rfl
  exact Derivable.assumption (Or.inl rfl)

theorem entryOnlyControl : Consistent entryOnly ∧
    ¬ NoIndependentEntry entryOnly anyInput a ∧
    ¬ ∃ Δ : Set Label, Derivable entryOnly (strictFull Δ a) := by
  have hc := consistent_of_rank entryOnly_rank
  have hsa : StrictlyGrounds entryOnly s a := Derivable.assumption (Or.inl rfl)
  refine ⟨hc, ?_, ?_⟩
  · intro hNo
    have hb : b ∈ BorrowedRegion entryOnly a :=
      Derivable.subsumptionWeakFullPartial
        (Derivable.assumption (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl
    refine hNo b hb ?_
    have hsD : s ∉ BorrowedRegion entryOnly a :=
      fun hs => strictStop_not_borrowed hc anyInput a s hs ⟨trivial, hsa⟩
    refine Supply.joint (h := withoutInputs (allMembers (fullRecords entryOnly))
      (BorrowedRegion entryOnly a)) (({s} : Set Label), b)
      ⟨Or.inl (Or.inr (Or.inl rfl)), ?_⟩ ?_
    · rintro u (hu | hu)
      · rw [Set.mem_singleton_iff.mp hu]; exact hsD
      · exact hu.elim
    · rintro u (hu | hu)
      · rw [Set.mem_singleton_iff.mp hu]
        exact Supply.intrinsic s ⟨trivial, hsa⟩
      · exact hu.elim
  · rintro ⟨Δ, hd⟩
    have hs := (strictFull_iff_fullSupply hc anyInput a).mp ⟨Δ, fun _ _ => trivial, hd⟩
    refine trap_obstruction _ _ {a, c} ⟨?_, ?_⟩ a (Or.inl rfl) hs
    · rintro x (rfl | rfl) ⟨-, hx⟩
      · exact not_strict_of_rank entryOnly_rank (x := a) (y := a) (by decide) hx
      · exact not_strict_of_rank entryOnly_rank (x := c) (y := a) (by decide) hx
    · rintro ⟨Γ, y⟩ hg hy
      rcases record_cases hg with h | h
      · rcases h with h | h | h | h | h
        · cases h
        · injection h with _ hy'
          change y = b at hy'
          subst hy'
          rcases hy with hy | hy <;> cases hy
        · injection h with hΓ _
          exact ⟨c, Or.inl (show c ∈ Γ by rw [show Γ = {b, c} from hΓ]; exact Or.inr rfl),
            Or.inr rfl⟩
        · injection h with _ hy'
          change y = b at hy'
          subst hy'
          rcases hy with hy | hy <;> cases hy
        · injection h with hΓ _
          exact ⟨a, Or.inl (show a ∈ Γ by rw [show Γ = {a} from hΓ]; rfl), Or.inl rfl⟩
      · rcases h with h | h | h | h | h <;> cases h

end Control

/-- The matched mixed, repaired, indirect and entry-only controls. -/
theorem controls : Control.Controls :=
  ⟨Control.mixedControl, Control.mixedRepairedControl, Control.indirectControl,
    Control.indirectRepairedControl, Control.entryOnlyControl⟩

end TruthCore.Results.Causality.BorrowedFullGround
