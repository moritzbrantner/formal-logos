module

public import TruthCore.Causality.JointSuppliers
public import TruthCore.Results.Causality.MaximumCausation.Solution

@[expose] public section
namespace TruthCore.Results.Causality.JointSuppliers
open TruthCore.Causality.JointSuppliers
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.HeadlessCausalAncestry (AncestorCone)

theorem joining {B P R : Type} (p : Profile B P R) (A D : Table p)
    (hIsolate : Isolation p A) (hOne : Individual p A D)
    (hRetain : RetainsInput p A D) (hInter : Intersection p A D) :
    LocalForksJoin (graph p) := by
  intro x y z hy hz
  obtain ⟨s, hs, ys, sub⟩ := hIsolate x y hy
  obtain ⟨t, ht, zt, incl⟩ := hIsolate x z hz
  have ds : D x s := hOne x y hy s hs (by rintro _ rfl; exact ys)
  have dt : D x t := hOne x z hz t ht (by rintro _ rfl; exact zt)
  obtain ⟨ha, hd⟩ := hInter x ⟨y, hy⟩ s t hs ht ds dt
  obtain ⟨k, _, ks, kt⟩ := hRetain x ⟨y, hy⟩ _ ha hd
  exact ⟨k, (Relation.reflTransGen_swap (r := (graph p).edge)).mpr (sub ks),
    (Relation.reflTransGen_swap (r := (graph p).edge)).mpr (incl kt)⟩

private theorem jointOfAll {B P R : Type} (p : Profile B P R) (A D : Table p)
    (ha : ∀ x, A x Set.univ)
    (hd : ∀ x, (∃ y, (graph p).edge y x) → ∀ s, every p x s → D x s) :
    Joint p A D := by
  intro x hx
  constructor
  · refine ⟨ha x, fun _ _ => ⟨hx, ?_, hd x hx _ (fun _ _ => trivial)⟩⟩
    rintro e (⟨y, _, rfl⟩ | he)
    · exact Set.mem_univ y
    · exact he.elim
  · intro s _ all
    exact hd x hx s fun y hy => all (some y) (.inl ⟨y, hy, rfl⟩)

private theorem canonical {B P R : Type} (p : Profile B P R)
    (hCompose : ActualEsseCauseComposes p) (hFork : LocalForksJoin (graph p)) :
    Isolation p (upstream p) ∧ Individual p (upstream p) (one p) ∧
    RetainsInput p (upstream p) (one p) ∧ Intersection p (upstream p) (one p) ∧
    Joint p (upstream p) (one p) := by
  refine ⟨?_, ?_, fun _ _ _ _ h => h, ?_, ?_⟩
  · intro x y _
    refine ⟨AncestorCone (graph p) y, ?_, Relation.ReflTransGen.refl, fun _ h => h⟩
    exact fun _ h _ k => Relation.ReflTransGen.trans k h
  · exact fun _ y hy _ _ h => ⟨y, hy, h (some y) rfl⟩
  · rintro x _ s t hs ht ⟨y, hy, ys⟩ ⟨z, hz, zt⟩
    refine ⟨fun u hu v hv => ⟨hs u hu.1 hv, ht u hu.2 hv⟩, ?_⟩
    obtain ⟨k, ky, kz⟩ := hFork x y z hy hz
    have py := (Relation.reflTransGen_swap (r := (graph p).edge)).mp ky
    have pz := (Relation.reflTransGen_swap (r := (graph p).edge)).mp kz
    have sk : k ∈ s := hs y ys py
    have tk : k ∈ t := ht z zt pz
    by_cases same : k.val = x.val
    · have eq : k = x := Subtype.ext same
      subst k
      exact ⟨y, hy, ys, ht x tk (Relation.ReflTransGen.single hy)⟩
    · have raw : Relation.TransGen (TruthCore.Latin.Aquinas.DeEnte.ActualEsseCause p)
          k.val x.val := (Relation.TransGen.tail' py hy).lift Subtype.val (fun _ _ h => h)
      exact ⟨k, ⟨same, k.property, x.property,
        Q44SourceSupply.causeOfChain p hCompose k.property raw⟩, sk, tk⟩
  · apply jointOfAll p _ _ (fun _ _ _ _ _ => trivial)
    rintro x ⟨y, hy⟩ s all
    exact ⟨y, hy, all y hy⟩

theorem realization : Realization := by
  intro B P R p hCompose
  constructor
  · exact fun h => ⟨_, _, canonical p hCompose h⟩
  · rintro ⟨A, D, hi, ho, hr, hm, _⟩
    exact joining p A D hi ho hr hm

open TruthCore.Causality.MaximumCausation.Control (plural)
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.JointSuppliers.Control (a b r)

private theorem needed (y : Node plural) (hy : (graph plural).edge y r) :
    (trial plural (unrestricted plural) (every plural) r).indispensable () (some y) := by
  refine ⟨⟨y, hy, rfl⟩, ?_⟩
  intro rest
  have delivered : every plural r {z | z ≠ y} := by
    apply rest _ trivial
    rintro e (⟨⟨k, _, rfl⟩, hk⟩ | he)
    · exact fun eq => hk (congrArg some eq)
    · exact he.elim
  exact delivered y hy rfl

private theorem insufficient (y z : Node plural) (hz : (graph plural).edge z r) (hne : z ≠ y) :
    ¬ (trial plural (unrestricted plural) (every plural) r).suffices {some y} none := by
  intro alone
  have delivered : every plural r {y} := alone _ trivial (by rintro _ rfl; exact rfl)
  exact hne (delivered z hz)

theorem tests : Control.Tests := by
  obtain ⟨⟨_, cp, _, jp, _⟩, ⟨ex, comp, conn, no, fail⟩, _⟩ := MaximumCausation.tests
  obtain ⟨i, o, h, m, j⟩ := canonical profile cp jp
  refine ⟨⟨i, o, h, m, j, jp⟩, ex, comp, conn, fail,
    MaximumCausation.sharedEffect plural _ ex comp conn fail.1, no, ?_⟩
  let A := unrestricted plural
  let D := every plural
  let E := one plural
  let F := fixed plural
  have iso : Isolation plural A := fun _ y _ =>
    ⟨AncestorCone (graph plural) y, trivial, Relation.ReflTransGen.refl, fun _ h => h⟩
  have allKeep (U : Table plural) : RetainsInput plural U D := by
    rintro x ⟨y, hy⟩ s _ all
    exact ⟨y, hy, all y hy⟩
  have allMeet : Intersection plural A D :=
    fun _ _ _ _ _ _ hs ht => ⟨trivial, fun y hy => ⟨hs y hy, ht y hy⟩⟩
  have iOne : Individual plural A E :=
    fun _ y hy _ _ h => ⟨y, hy, h (some y) rfl⟩
  have keeps : RetainsInput plural A E := fun _ _ _ _ h => h
  have fixedOne : Individual plural F D := by
    intro x y _ s h _
    change s = Set.univ at h
    subst s
    exact fun _ _ => trivial
  have fixedMeet : Intersection plural F D := by
    intro x _ s t hs ht _ _
    change s = Set.univ at hs
    change t = Set.univ at ht
    subst s t
    rw [Set.inter_self]
    exact ⟨rfl, fun _ _ => trivial⟩
  have allOne : Individual plural A A := fun _ _ _ _ _ _ => trivial
  have alwaysMeet : Intersection plural A A := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
  have ha : (graph plural).edge a r :=
    ⟨(fun h => nomatch h), trivial, trivial, .inl ⟨rfl, rfl⟩⟩
  have hb : (graph plural).edge b r :=
    ⟨(fun h => nomatch h), trivial, trivial, .inr ⟨rfl, .inl rfl⟩⟩
  have ne : a ≠ b := fun he => nomatch congrArg Subtype.val he
  refine ⟨⟨jointOfAll plural A D (fun _ => trivial) (fun _ _ _ h => h),
      iso, allKeep A, allMeet, fun hi => no (joining plural A D iso hi (allKeep A) allMeet),
      needed a ha, needed b hb, insufficient a b hb ne.symm, insufficient b a ha ne⟩,
    ⟨?_, iso, iOne, keeps, fun hm => no (joining plural A E iso iOne keeps hm)⟩,
    ⟨jointOfAll plural F D (fun _ => rfl) (fun _ _ _ h => h), fixedOne, allKeep F, fixedMeet,
      fun hi => no (joining plural F D hi fixedOne (allKeep F) fixedMeet)⟩,
    ⟨jointOfAll plural A A (fun _ => trivial) (fun _ _ _ _ => trivial),
      iso, allOne, alwaysMeet, fun hr => no (joining plural A A iso allOne hr alwaysMeet)⟩⟩
  apply jointOfAll plural A E (fun _ => trivial)
  rintro x ⟨y, hy⟩ s all
  exact ⟨y, hy, all y hy⟩

end TruthCore.Results.Causality.JointSuppliers
