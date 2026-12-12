module

public import TruthCore.Explanation.ValueOverlap
public import TruthCore.Results.Modal.FiniteHitting.Solution
public import TruthCore.Results.Modal.PopulationClosureExactImpliesAmalgamation.Solution
public import TruthCore.Results.Explanation.ValueIndependence.Solution
public import TruthCore.Results.Explanation.ValueSelection.Solution

@[expose] public section
namespace TruthCore.Results.Explanation.ValueOverlap
open TruthCore.Explanation.ValueOverlap
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Modal.FiniteHitting (component)

/-- The order conditions are used on candidates only, with no premise
about actual selection or accessibility. -/
theorem common {W B X : Type} (V : ValueAccount W B X) (concrete : B → Prop)
    (top : TopDominance V) (meet : Intersections V) (gain : Gains V)
    (pop : Populated V concrete) (finite : FiniteTop V concrete) :
    ∃ b, concrete b ∧ ∀ x, Undominated V x → V.inhabits x b := by
  let M := {x // Undominated V x}
  obtain ⟨a, ha⟩ := finite
  have closed : ExactMeetClosure (component M) (member V concrete) a := by
    intro x y _ _
    obtain ⟨i, _, hi⟩ := meet x.val x.val y.val trivial trivial
    have peak : Undominated V i := by
      intro z hz
      obtain ⟨j, _, hj⟩ := gain _ y.val i hi (top _ z i x.property hz)
      exact y.property j hj
    refine ⟨⟨i, peak⟩, trivial, fun b => ?_⟩
    exact ⟨fun h => ⟨⟨h.1, ((hi b).mp h.2).1⟩, h.1, ((hi b).mp h.2).2⟩,
      fun h => ⟨h.1.1, (hi b).mpr ⟨h.1.2, h.2.2⟩⟩⟩
  have am := Modal.PopulationClosureExactImpliesAmalgamation.checks M B _ _ _ closed
  obtain ⟨b, hb⟩ := Modal.FiniteHitting.oneFinite_deRe (member V concrete) a
    (fun x _ => pop x.val x.property) am ⟨a, ha⟩
  exact ⟨b, (hb a trivial).1, fun x hx => (hb ⟨x, hx⟩ trivial).2⟩

theorem necessary {W B X : Type} (V : ValueAccount W B X) (concrete : B → Prop)
    (grounds : W → B → B → Prop) (w : W)
    (law : PermissiveLaw V) (through : ExistenceThroughRealization V)
    (top : TopDominance V) (meet : Intersections V) (gain : Gains V)
    (pop : Populated V concrete) (finite : FiniteTop V concrete) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  obtain ⟨b, hb, h⟩ := common V concrete top meet gain pop finite
  exact ⟨b, hb, AbstractValueFoundation.valueNecessitated V law through b h w⟩

open TruthCore.Explanation.ValueOverlap.Test
open TruthCore.Explanation.ValueIndependence.Control (account)
open TruthCore.Explanation.ValueSelection.Example (changing members)
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.GoodFavouring.Model (better fits fitOrder)
open TruthCore.German.Kant.CosmologicalInference (Ontic)

private theorem scoreTest {W B X : Type} (V : ValueAccount W B X) (score : X → Int)
    (h : Supermodular V score) : TopDominance V ∧ Intersections V ∧ Gains V := by
  obtain ⟨rank, meet, inc⟩ := h
  refine ⟨?_, meet, ?_⟩
  · intro x y z hx hy
    exact (rank x z).mpr (lt_of_lt_of_le ((rank y z).mp hy)
      (le_of_not_gt (fun e => hx y ((rank y x).mpr e))))
  · intro x y i hi hx
    obtain ⟨j, hj, h⟩ := inc x y i hi
    have := (rank x i).mp hx
    exact ⟨j, hj, (rank j y).mpr (by omega)⟩

private theorem binaryGains {W B : Type} (o : Ontic W B) (out : W → Set B)
    (P : Set B → Prop) (mono : Monotone P) :
    Gains (binary o out P) ↔ ∀ x y, P x → P y → P (x ∩ y) := by
  constructor
  · intro g x y hx hy
    by_contra fail
    obtain ⟨_, _, h⟩ := g x y (x ∩ y) (fun _ => Iff.rfl) ⟨hx, fail⟩
    exact h.2 hy
  · intro meet x y i hi h
    refine ⟨x ∪ y, fun _ => Iff.rfl, mono Set.subset_union_left h.1, fun hy => h.2 ?_⟩
    have eq : i = x ∩ y := Set.ext hi
    exact eq.symm ▸ meet x y h.1 hy

private theorem success : SuccessTest := by
  rintro W B o out P mono empty ⟨t, fin, ht⟩
  rw [binaryGains o out P mono]
  constructor
  · intro meet
    let A := {x : Set B | x ⊆ t ∧ P x}
    have hf : A.Finite := fin.finite_subsets.subset (fun _ hx => hx.1)
    obtain ⟨s, ⟨sub, hs⟩, minimal⟩ := hf.exists_minimal ⟨t, Set.Subset.rfl, ht⟩
    have inhabited : s.Nonempty := by
      by_contra h
      exact empty (Set.not_nonempty_iff_eq_empty.mp h ▸ hs)
    refine ⟨s, fin.subset sub, inhabited, fun x => ⟨fun hx => ?_, fun h => mono h hs⟩⟩
    have inc : s ⊆ s ∩ x :=
      minimal (y := s ∩ x) ⟨Set.inter_subset_left.trans sub, meet _ _ hs hx⟩
        Set.inter_subset_left
    exact inc.trans Set.inter_subset_right
  · rintro ⟨s, _, _, h⟩ x y hx hy
    exact (h _).mpr (Set.subset_inter ((h x).mp hx) ((h y).mp hy))

private theorem binaryTop {W B : Type} (o : Ontic W B) (out : W → Set B)
    (P : Set B → Prop) :
    TopDominance (binary o out P) ∧ Intersections (binary o out P) := by
  refine ⟨?_, fun _ x y _ _ => ⟨x ∩ y, trivial, fun _ => Iff.rfl⟩⟩
  intro x y z hx h
  exact ⟨Classical.byContradiction fun hn => hx y ⟨h.1, hn⟩, h.2⟩

private theorem finiteBool {X : Type} (V : ValueAccount Bool Bool X)
    (h : PermissiveLaw V) : FiniteTop V (fun _ => True) := by
  obtain ⟨x, hx⟩ := (h false).1
  exact ⟨⟨x, (h false).2 x hx⟩, Set.toFinite _⟩

private theorem bareTable (P : Set Bool → Prop) (h : ∀ w, P {w}) :
    Bare (table P) false := by
  refine ⟨⟨?_, ?_, ⟨false, trivial, rfl⟩, ?_⟩,
    AbstractValueFoundation.Control.bare_no_necessary _⟩
  · intro w
    exact ⟨⟨{w}, rfl⟩, fun x hx _ hy => hy.2 ((show x = {w} from hx).symm ▸ h w)⟩
  · intro w b
    change w = b ↔ ∃ x : Set Bool, x = {w} ∧ b ∈ x
    simp [eq_comm]
  · intro b _ hb
    exact ⟨hb, true, trivial, fun ht => Bool.noConfusion (hb.trans ht.symm)⟩

private theorem noGain :
    ¬ Gains (changing (better .actual)) := by
  intro g
  obtain ⟨_, _, h⟩ := g .c .d .none (by
    intro b
    cases b <;> simp [changing, members]) ⟨rfl, rfl⟩
  exact Bool.noConfusion h.2

private theorem companion :
    TopDominance account ∧ Intersections account ∧ Gains account := by
  have peak (x : Outcome) : fits .actual x = true ↔ account.inhabits x true := by
    cases x <;> simp [account, fits]
  have low (x : Outcome) : fits .actual x = false → ∀ b, ¬ account.inhabits x b := by
    cases x <;> simp [fits, account]
  refine ⟨?_, ?_, ?_⟩
  · intro x y other hx hy
    refine ⟨?_, hy.2⟩
    cases h : fits .actual x with
    | true => rfl
    | false => exact (hx y ⟨hy.1, h⟩).elim
  · intro _ x y _ _
    have chain : (∀ b, account.inhabits x b → account.inhabits y b) ∨
        (∀ b, account.inhabits y b → account.inhabits x b) := by
      cases x <;> cases y <;> simp [account]
    rcases chain with h | h
    · exact ⟨x, trivial, fun b => ⟨fun p => ⟨p, h b p⟩, And.left⟩⟩
    · exact ⟨y, trivial, fun b => ⟨fun p => ⟨h b p, p⟩, And.right⟩⟩
  · intro x y i hi h
    have hy : fits .actual y = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact low i h.2 true ((hi true).mpr ⟨(peak _).mp h.1, (peak y).mp yes⟩)
    exact ⟨x, fun b => ⟨Or.inl, fun p => p.resolve_right (low y hy b)⟩, h.1, hy⟩

private theorem tailTest :
    Bare tails 0 ∧ TopDominance tails ∧ Intersections tails ∧ Gains tails ∧
    Populated tails (fun _ => True) ∧ ¬ FiniteTop tails (fun _ => True) := by
  let p (x : Set Nat) := ∃ n, ∀ b, finiteCoverTailPresent b n → b ∈ x
  let out (n : Nat) := {b | finiteCoverTailPresent b n}
  have succeeds (n : Nat) : p (out n) := ⟨n, fun _ h => h⟩
  have mono : Monotone p := by
    rintro x y inc ⟨n, hn⟩
    exact ⟨n, fun b h => inc (hn b h)⟩
  have peak (x) (hx : Undominated tails x) : p x :=
    Classical.byContradiction fun h => hx (out 0) ⟨succeeds 0, h⟩
  have laws := binaryTop tails.ontic out p
  obtain ⟨_, _, _, notCommon, cost, _⟩ := Modal.FiniteHitting.tailBoundary
  refine ⟨⟨⟨?_, ?_, ⟨0, trivial, Nat.le_refl 0⟩, ?_⟩,
    fun ⟨b, _, _, hb⟩ => notCommon ⟨b, hb⟩⟩, laws.1, laws.2, ?_, ?_, ?_⟩
  · intro w
    refine ⟨⟨out w, rfl⟩, ?_⟩
    intro x hx _ hy
    exact hy.2 ((show x = out w from hx).symm ▸ succeeds w)
  · intro w b
    exact ⟨fun h => ⟨out w, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  · intro b _ hb
    exact ⟨hb, b + 1, trivial, Nat.not_succ_le_self _⟩
  · apply (binaryGains tails.ontic out p mono).mpr
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun b hb => ⟨hn b (le_trans (le_max_left n m) hb),
      hm b (le_trans (le_max_right n m) hb)⟩⟩
  · intro x hx
    obtain ⟨n, hn⟩ := peak x hx
    exact ⟨n, trivial, hn n (Nat.le_refl _)⟩
  · rintro ⟨x, hf⟩
    obtain ⟨n, hn⟩ := peak x.val x.property
    exact cost.2.1 n (hf.subset fun b hb => ⟨trivial, hn b hb⟩)

theorem certificate : Certificate := by
  have prior := ValueSelection.selectionCertificate.2
  obtain ⟨law, ex, through, shared, _⟩ := ValueIndependence.valueIndependenceControls
  obtain ⟨_, _, _, _, _, _, bare, absent, _⟩ := prior.2.2.1 (better .actual) (Or.inl rfl)
  have sat := bareTable Set.Nonempty (fun w => ⟨w, rfl⟩)
  have flat := bareTable (fun _ => True) (fun _ => trivial)
  have tab (P : Set Bool → Prop) : TopDominance (table P) ∧ Intersections (table P) :=
    binaryTop _ _ _
  have sub : Bare restricted false := by
    refine ⟨⟨fun w => ⟨⟨⟨{w}, w, rfl⟩, rfl⟩, fun _ _ _ h => h⟩,
      ?_, bare.2.2⟩, absent⟩
    intro w b
    refine ⟨fun h => ⟨⟨{w}, w, rfl⟩, rfl, (show w = b from h).symm⟩, ?_⟩
    rintro ⟨x, hx, hb⟩
    change x.val = {w} at hx
    change b ∈ x.val at hb
    rw [hx] at hb
    exact (Set.mem_singleton_iff.mp hb).symm
  refine ⟨fun _ _ _ => scoreTest, success, prior.1,
    ⟨rfl, rfl, law, through, companion.1, companion.2.1, companion.2.2,
      fun x h => ⟨true, trivial, shared x h⟩, finiteBool account law,
      ⟨law, through, true, trivial, shared⟩,
      ⟨Or.inr rfl, true, trivial, by intro h; cases h <;> contradiction⟩,
      prior.2.1 account rfl law ex, ⟨bare, absent⟩, noGain⟩,
    ⟨sat, (tab _).1, (tab _).2, ?_, ?_, finiteBool _ sat.1.1⟩,
    ⟨flat, (tab _).1, (tab _).2, ?_, ?_, finiteBool _ flat.1.1⟩,
    ⟨sub, fun _ _ _ _ h => h.elim, ?_, fun _ _ _ _ h => h.elim, ?_,
      finiteBool _ sub.1.1⟩, tailTest⟩
  · intro gain
    obtain ⟨_, _, h⟩ := gain {false} {true} ∅ (by
      intro b
      change b ∈ (∅ : Set Bool) ↔ b ∈ ({false} : Set Bool) ∧ b ∈ ({true} : Set Bool)
      cases b <;> simp) ⟨⟨false, rfl⟩, by simp⟩
    exact h.2 ⟨true, rfl⟩
  · intro x hx
    have h : x.Nonempty :=
      Classical.byContradiction fun n => hx {false} ⟨⟨false, rfl⟩, n⟩
    obtain ⟨b, hb⟩ := h
    exact ⟨b, trivial, hb⟩
  · exact fun _ _ _ _ h => (h.2 trivial).elim
  · intro pop
    obtain ⟨_, _, h⟩ := pop ∅ (fun _ h => h.2 trivial)
    exact h
  · intro meet
    let x : {s : Set Bool // s.Nonempty} := ⟨{false}, false, rfl⟩
    let y : {s : Set Bool // s.Nonempty} := ⟨{true}, true, rfl⟩
    obtain ⟨z, _, h⟩ := meet x x y trivial trivial
    obtain ⟨b, hb⟩ := z.property
    obtain ⟨hx, hy⟩ := (h b).mp hb
    exact Bool.noConfusion ((show b = false from hx).symm.trans (show b = true from hy))
  · intro x _
    obtain ⟨b, hb⟩ := x.property
    exact ⟨b, trivial, hb⟩

/-- A worked application. A symmetry can transport the membership
column of any concrete individual to that of any other. This constrains
the ranking and membership together, leaving realization free. -/
theorem allConcrete {W B X : Type} (V : ValueAccount W B X) (concrete : B → Prop)
    (law : PermissiveLaw V) (through : ExistenceThroughRealization V)
    (top : TopDominance V) (meet : Intersections V) (gain : Gains V)
    (pop : Populated V concrete) (finite : FiniteTop V concrete)
    (symmetry : ∀ a b, concrete a → concrete b →
      ∃ σ : V.better ≃r V.better, ∀ x, V.inhabits (σ x) a ↔ V.inhabits x b)
    (b : B) (hb : concrete b) (w : W) : V.ontic.ExistsAt w b := by
  obtain ⟨a, ha, persistent⟩ := common V concrete top meet gain pop finite
  obtain ⟨σ, transfer⟩ := symmetry a b ha hb
  refine (AbstractValueFoundation.valueNecessitated V law through b ?_ w).1
  intro x hx
  exact (transfer x).mp (persistent _ (fun y hy => hx (σ.symm y) (σ.symm_apply_rel.mpr hy)))

/-- The order ranks only the pair above omission. The singletons are
incomparable with both. This tests the top condition separately. -/
theorem withoutDominance :
    let V := {table (fun _ => True) with better := fun x y => x = Set.univ ∧ y = ∅}
    Bare V false ∧ ¬ TopDominance V ∧ Intersections V ∧ Gains V ∧
      Populated V (fun _ => True) ∧ FiniteTop V (fun _ => True) := by
  let V := {table (fun _ => True) with better := fun x y => x = Set.univ ∧ y = ∅}
  have singleton (w : Bool) : Undominated V {w} :=
    fun _ h => Set.singleton_ne_empty w h.2
  have law : PermissiveLaw V := by
    intro w
    exact ⟨⟨{w}, rfl⟩, fun x hx => (show x = {w} from hx).symm ▸ singleton w⟩
  have old := bareTable (fun _ => True) (fun _ => trivial)
  refine ⟨⟨⟨law, old.1.2⟩, old.2⟩, ?_, fun _ x y _ _ => ⟨x ∩ y, trivial, fun _ => Iff.rfl⟩,
    ?_, ?_, finiteBool V law⟩
  · intro h
    have eq : ({false} : Set Bool) = Set.univ :=
      (h {false} Set.univ ∅ (singleton false) ⟨rfl, rfl⟩).1
    have mem : true ∈ ({false} : Set Bool) := eq.symm ▸ Set.mem_univ true
    exact Bool.noConfusion (show true = false from mem)
  · intro x y i hi h
    change x = Set.univ ∧ i = ∅ at h
    have eq : i = x ∩ y := Set.ext hi
    rw [h.1, Set.univ_inter] at eq
    exact ⟨x, fun b => ⟨Or.inl, fun _ => (show b ∈ x by simp [h.1])⟩, h.1, eq.symm.trans h.2⟩
  · intro x hx
    obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr (show x ≠ ∅ from
      fun eq => hx Set.univ ⟨rfl, eq⟩)
    exact ⟨b, trivial, hb⟩

end TruthCore.Results.Explanation.ValueOverlap
