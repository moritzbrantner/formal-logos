module

public import TruthCore.Causality.SupplierEvidence
public import TruthCore.Results.Causality.MaximumCausation.Solution

@[expose] public section
namespace TruthCore.Results.Causality.SupplierEvidence
open TruthCore.Causality.SupplierEvidence
open TruthCore.Causality.JointSuppliers (Node)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.HeadlessCausalAncestry (AncestorCone)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

private theorem joinOfGap {B P R I V : Type} (p : Profile B P R)
    {y z : Node p} {f g : (Node p → I) → V} {F S : Set (V × V)}
    (hf : Local p y f) (hg : Local p z g)
    (reported : visible F f g = S) (gap : Gap F S) :
    Relation.Join (Relation.ReflTransGen (fun u v => (graph p).edge v u)) y z := by
  classical
  subst S
  obtain ⟨_, ⟨⟨s, rfl⟩, _⟩, _, ⟨⟨t, rfl⟩, _⟩, keep, missing⟩ := gap
  by_contra disjoint
  let mix := fun k => if k ∈ AncestorCone (graph p) y then s k else t k
  have first : f mix = f s := hf _ _ (fun _ hk => ite_eq_left hk)
  have second : g mix = g t := by
    apply hg
    intro k hk
    apply ite_eq_right
    intro h
    exact disjoint ⟨k, (Relation.reflTransGen_swap (r := (graph p).edge)).mpr h,
      (Relation.reflTransGen_swap (r := (graph p).edge)).mpr hk⟩
  exact missing ⟨⟨mix, Prod.ext first second⟩, keep⟩

theorem joining {B P R I V : Type} (p : Profile B P R)
    (read : Readout p I V) (keep seen : Register p V)
    (hLocal : LocalOutputs p read) (hCover : Coverage p read keep seen)
    (hMissing : MissingPairs p keep seen) : LocalForksJoin (graph p) := by
  intro x y z hy hz
  by_cases same : y = z
  · subst z
    exact ⟨y, .refl, .refl⟩
  exact joinOfGap p (hLocal x y hy) (hLocal x z hz)
    (hCover x y z hy hz same) (hMissing x y z hy hz same)

open TruthCore.Causality.SupplierEvidence.Control
open TruthCore.Causality.JointSuppliers.Control (a b r)
open TruthCore.Causality.MaximumCausation.Control (plural)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)

private theorem separate :
    ¬ Relation.Join (Relation.ReflTransGen (fun u v => (graph plural).edge v u)) a b := by
  have na : ∀ y, ¬ (graph plural).edge y a := by
    intro y h
    rcases h.2.2.2 with ⟨_, h⟩ | ⟨_, h | h⟩ <;> cases h
  have nb : ∀ y, ¬ (graph plural).edge y b := by
    intro y h
    rcases h.2.2.2 with ⟨_, h⟩ | ⟨_, h | h⟩ <;> cases h
  rintro ⟨k, ha, hb⟩
  have ka : k = a := (Relation.reflTransGen_iff_eq
    (r := fun u v => (graph plural).edge v u) na).mp ha
  have kb : k = b := (Relation.reflTransGen_iff_eq
    (r := fun u v => (graph plural).edge v u) nb).mp hb
  exact nomatch congrArg Subtype.val (ka.symm.trans kb)

private theorem standing {V : Type} {F S : Set (V × V)} (sub : S ⊆ F) :
    true ∈ possible F S := by
  have link : (graph profile).edge a b :=
    ⟨by decide, trivial, trivial, .inl ⟨rfl, by decide⟩⟩
  let m : Pair profile a b V :=
    ⟨S, fun s => (s a).val.1, fun s => (s a).val.2,
      fun _ _ h => congrArg (fun u : S => u.val.1) (h Relation.ReflTransGen.refl),
      fun _ _ h => congrArg (fun u : S => u.val.2) (h (Relation.ReflTransGen.single link))⟩
  refine ⟨.inl m, ?_, rfl⟩
  change visible F m.left m.right = S
  apply Set.ext
  intro u
  constructor
  · rintro ⟨⟨s, rfl⟩, _⟩
    exact (s a).property
  · exact fun h => ⟨⟨fun _ => ⟨u, h⟩, rfl⟩, sub h⟩

private theorem pluralFit {V : Type} {F S : Set (V × V)} (sub : S ⊆ F) :
    false ∈ possible F S ↔ ¬ Gap F S := by
  constructor
  · rintro ⟨m, hm, tag⟩ gap
    cases m with
    | inl m => cases tag
    | inr m =>
      exact separate (joinOfGap plural m.first m.second
        (show visible F m.left m.right = S from hm) gap)
  · intro noGap
    let m : Pair plural a b V :=
      ⟨S, fun s => (s a).val.1, fun s => (s b).val.2,
        fun _ _ h => congrArg (fun u : S => u.val.1) (h Relation.ReflTransGen.refl),
        fun _ _ h => congrArg (fun u : S => u.val.2) (h Relation.ReflTransGen.refl)⟩
    refine ⟨.inr m, ?_, rfl⟩
    change visible F m.left m.right = S
    apply Set.ext
    intro u
    constructor
    · rintro ⟨⟨s, rfl⟩, keep⟩
      by_contra missing
      exact noGap ⟨_, (s a).property, _, (s b).property, keep, missing⟩
    · exact fun h => ⟨⟨fun _ => ⟨u, h⟩, rfl⟩, sub h⟩

theorem comparison : Comparison := by
  obtain ⟨⟨_, _, _, yes, _⟩, ⟨_, _, _, no, miss⟩, _⟩ := MaximumCausation.tests
  refine ⟨⟨⟨by decide, trivial, trivial, .inl ⟨rfl, by decide⟩⟩,
      ⟨by decide, trivial, trivial, .inr ⟨rfl, rfl⟩⟩, yes⟩,
    ⟨⟨by decide, trivial, trivial, .inl ⟨rfl, rfl⟩⟩,
      ⟨by decide, trivial, trivial, .inr ⟨rfl, .inl rfl⟩⟩, no, miss⟩, ?_⟩
  intro V F S _ sub
  refine ⟨standing sub, pluralFit sub, fun fixed => (pluralFit sub).mpr ?_⟩
  rintro ⟨u, hu, v, hv, _, absent⟩
  rcases fixed with left | right
  · have eq : u.1 = v.1 := left ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact absent (by rw [eq]; exact hv)
  · have eq : v.2 = u.2 := right ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩
    exact absent (by rw [eq]; exact hu)

theorem unfilteredGap : Gap Set.univ diagonal :=
  ⟨(true, true), rfl, (false, false), rfl, trivial, Ne.symm Bool.false_ne_true⟩

theorem shift : Shift := by
  have present : diagonal.Nonempty := ⟨(false, false), rfl⟩
  obtain ⟨both, fits, _⟩ := comparison.2.2 Bool diagonal diagonal present (fun _ h => h)
  obtain ⟨one, unique, _⟩ := comparison.2.2 Bool Set.univ diagonal present (Set.subset_univ _)
  constructor
  · apply Set.eq_univ_of_forall
    rintro (_ | _)
    · apply fits.mpr
      rintro ⟨_, _, _, _, kept, absent⟩
      exact absent kept
    · exact both
  · apply Set.ext
    rintro (_ | _)
    · exact ⟨fun h => (unique.mp h unfilteredGap).elim, fun h => (Bool.false_ne_true h).elim⟩
    · exact ⟨fun _ => rfl, fun _ => one⟩

end TruthCore.Results.Causality.SupplierEvidence
