module

public import TruthCore.Causality.RootReplacement
public import TruthCore.Results.Causality.RootCoexistence.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootReplacement
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootReplacement
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SubtractionArgument (NoNewcomer SubtractableAt)
open TruthCore.Causality.RootCoexistence (Local Stable)
open TruthCore.Logic (ExcludedMiddle)

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hEM : ExcludedMiddle) (hUnique : UniqueActualRootAt m w)
    (hSupply : Supplied m w) (hBack : Reflected m w) (hSub : SubtractableAt m w) :
    NecessaryActualRootAt m w := by
  obtain ⟨x, hx, uniq⟩ := hUnique
  refine ⟨x, hx, ?_⟩
  intro u hu
  rcases hEM (m.ontic.ExistsAt u x) with h | h
  · exact h
  obtain ⟨v, hv, gone, small⟩ := hSub x hx.1 ⟨u, hu, h⟩
  obtain ⟨y, hy⟩ := hSupply v hv small
  exact (gone ((uniq y (hBack v hv small y hy)) ▸ hy.1.2)).elim

/-- If every world realizing this absence brings in someone new,
compactness gives a single finite list of possible newcomers. -/
theorem listOfCover {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace W)
    (hc : CompactLoss m w T) (ho : OpenArrival m w T) (x : B)
    (hx : ActualConcrete m w x) (h : ∀ v ∈ missing m w x, ¬ NoNewcomer m w v) :
    ∃ s : Set B, s ⊆ outsiders m w ∧ s.Finite ∧
      ∀ v ∈ missing m w x, ∃ y ∈ s, m.ontic.ExistsAt v y := by
  let _ : TopologicalSpace W := T
  let U (y : B) : Set W := {v | m.ontic.ExistsAt v y}
  have covers : missing m w x ⊆ ⋃ y ∈ outsiders m w, U y := by
    intro v hv
    by_contra miss
    apply h v hv
    intro y hy
    refine ⟨hy.1, ?_⟩
    by_contra absent
    exact miss (Set.mem_iUnion₂.mpr ⟨y, ⟨hy.1, absent⟩, hy.2⟩)
  obtain ⟨s, hs, fin, sub⟩ := (hc x hx).elim_finite_subcover_image ho covers
  refine ⟨s, hs, fin, ?_⟩
  intro v hv
  obtain ⟨y, hy, hit⟩ := Set.mem_iUnion₂.mp (sub hv)
  exact ⟨y, hy, hit⟩

theorem subtract {W B : Type} (m : Profile W B) (w : W) (T : TopologicalSpace W)
    (hAvoid : Avoid m w) (hCompact : CompactLoss m w T) (hOpen : OpenArrival m w T) :
    SubtractableAt m w := by
  intro x hx lost
  by_contra no
  obtain ⟨s, hs, fin, hits⟩ := listOfCover m w T hCompact hOpen x hx
    (fun v hv small => no ⟨v, hv.1, hv.2, small⟩)
  obtain ⟨v, hv, avoids⟩ := hAvoid x hx lost s hs fin
  obtain ⟨y, hy, here⟩ := hits v hv
  exact avoids y hy here

theorem finite {W B : Type} (m : Profile W B) (w : W) (hSub : SubtractableAt m w) :
    Avoid m w := by
  intro x hx gone s hs _
  obtain ⟨v, hv, miss, small⟩ := hSub x hx gone
  exact ⟨v, ⟨hv, miss⟩, fun y hy h => (hs hy).2 (small y ⟨(hs hy).1, h⟩).2⟩

theorem supply {W B : Type} (m : Profile W B) (w : W) (hLocal : Local m w) :
    Supplied m w := by
  intro v hv _
  obtain ⟨y, hy, _⟩ := hLocal v hv
  exact ⟨y, hy⟩

theorem cover : Cover := by
  rintro W B m w T ⟨r, hr, only⟩ supp back hc ho x hx _
  apply listOfCover m w T hc ho x hx.1
  intro v hv small
  obtain ⟨y, hy⟩ := supp v hv.1 small
  have eq := (only y (back v hv.1 small y hy)).trans (only x hx).symm
  exact hv.2 (eq ▸ hy.1.2)

open TruthCore.Causality.RootReplacement.Control
open TruthCore.Causality.RetainedGround.Model (table swap pair)
open TruthCore.Causality.RootCoexistence.Model (demotion)

theorem unlimited (s : Set Nat) : @IsCompact Nat ⊤ s := by
  let _ : TopologicalSpace Nat := ⊤
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho cov
  rcases s.eq_empty_or_nonempty with h | ⟨n, hn⟩
  · exact ⟨∅, by simp [h]⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cov hn)
  have all := (TopologicalSpace.isOpen_top_iff (U i)).mp (ho i)
  have full := all.resolve_left (fun h => by rw [h] at hi; exact hi)
  exact ⟨{i}, fun x _ => Set.mem_iUnion₂.mpr ⟨i, by simp, by rw [full]; trivial⟩⟩

theorem tests : Control.Tests := by
  have roots (n : Nat) : UniqueActualRootAt exchange n :=
    ⟨n, ⟨⟨trivial, rfl⟩, fun _ g => g.2.2.2.2⟩, fun _ h => h.1.2.symm⟩
  have loc : Local exchange 0 := fun n _ => roots n
  have st : Stable exchange 0 :=
    fun _ _ _ _ _ _ h => ⟨⟨trivial, h⟩, fun _ g => g.2.2.2.2⟩
  have back : Reflected exchange 0 :=
    fun _ _ small y hy => ⟨small y hy.1, fun _ g => g.2.2.2.2⟩
  have avoids : Avoid exchange 0 := by
    intro x hx _ s _ fin
    obtain ⟨n, bound⟩ := fin.bddAbove
    refine ⟨n+1, ⟨trivial, ?_⟩, ?_⟩
    · change n+1 ≠ x
      rw [← show 0 = x from hx.2]
      exact Nat.succ_ne_zero _
    · intro y hy he
      change n+1 = y at he
      subst y
      exact Nat.not_succ_le_self n (bound hy)
  have never : ¬ NecessaryActualRootAt exchange 0 := by
    rintro ⟨x, hx, h⟩
    exact Nat.succ_ne_zero 0 ((show 1 = x from h 1 trivial).trans hx.1.2.symm)
  have noSub : ¬ SubtractableAt exchange 0 := fun h =>
    never (necessary _ _ Classical.em (roots 0) (supply _ _ loc) back h)
  have op : OpenArrival exchange 0 ⊥ := fun _ _ => trivial
  have comp : CompactLoss exchange 0 ⊤ := fun _ _ => unlimited _
  obtain ⟨⟨ls, _, us, _, ns⟩, ⟨ld, _, ud, _, nd⟩, ⟨_, _, _, multi, _⟩, _⟩ :=
    RootCoexistence.tests
  have sd : SubtractableAt demotion true :=
    fun _ _ ⟨v, hv, h⟩ => ⟨v, hv, h, fun y _ => ⟨trivial, .inl rfl⟩⟩
  have bs : Reflected swap false :=
    fun _ _ small y hy => ⟨small y hy.1, fun _ g => g.2.2.2.2⟩
  have cs : CompactLoss swap false ⊥ := fun _ _ =>
    @Set.Finite.isCompact _ ⊥ _ (Set.toFinite _)
  have os : OpenArrival swap false ⊥ := fun _ _ => trivial
  refine ⟨⟨?_, ?_⟩, ⟨loc, st, roots 0, supply _ _ loc, back, avoids, noSub, never, op,
      fun hc => noSub (subtract _ _ _ avoids hc op), comp,
      fun ho => noSub (subtract _ _ _ avoids comp ho)⟩,
    ⟨ud, supply _ _ ld, sd, fun h => nd (necessary _ _ Classical.em ud (supply _ _ ld) h sd), nd⟩,
    ⟨us, supply _ _ ls, bs, cs, os, fun ha =>
      ns (necessary _ _ Classical.em us (supply _ _ ls) bs (subtract _ _ _ ha cs os)), ns⟩, ?_⟩
  · intro v _ small
    cases v with
    | none => exact ⟨false, ⟨trivial, .inl rfl⟩, fun _ h => Bool.noConfusion h.2.2.2.2.1⟩
    | some b => exact ⟨b, ⟨trivial, .inr rfl⟩, fun _ h => Bool.noConfusion h.2.2.2.2.1⟩
  · exact fun h => multi (fun v _ => h v trivial)
  · have sole (v : Option Bool) : UniqueActualRootAt spare v := by
      refine ⟨none, ⟨⟨trivial, .inl rfl⟩, fun _ h => h.2.2.2.2.2 rfl⟩, ?_⟩
      intro y hy
      by_contra ne
      exact hy.2 none ⟨trivial, .inl rfl, .inl rfl, hy.1.2, rfl, ne⟩
    have sub : SubtractableAt spare (some false) := by
      rintro x _ ⟨v, _, h⟩
      refine ⟨none, trivial, fun hx => h (.inl (hx.elim id id)), ?_⟩
      exact fun _ hy => ⟨trivial, .inl (hy.2.elim id id)⟩
    have supp := supply spare (some false) (fun v _ => sole v)
    have reflect : Reflected spare (some false) := by
      intro v _ _ y hy
      have eq : y = none := by
        by_contra ne
        exact hy.2 none ⟨trivial, .inl rfl, .inl rfl, hy.1.2, rfl, ne⟩
      subst y
      exact ⟨⟨trivial, .inl rfl⟩, fun _ h => h.2.2.2.2.2 rfl⟩
    exact ⟨sole _, supp, reflect, (fun _ _ => @Set.Finite.isCompact _ ⊥ _ (Set.toFinite _)),
      fun _ _ => trivial, finite _ _ sub, ⟨none, trivial, by simp [spare, table]⟩,
      ⟨trivial, by simp [spare, table]⟩, .inr rfl, necessary _ _ Classical.em (sole _) supp reflect sub⟩

end TruthCore.Results.Causality.RootReplacement
