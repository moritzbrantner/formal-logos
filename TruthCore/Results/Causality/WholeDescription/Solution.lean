module

public import TruthCore.Causality.WholeDescription
public import TruthCore.Results.Causality.DirectRootSupply.Solution
public import TruthCore.Results.Causality.TermSenseForks4.Solution

@[expose] public section
namespace TruthCore.Results.Causality.WholeDescription
open TruthCore.Causality.WholeDescription
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.DirectRootSupply (EsseCauseHasPath paths)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.TermSenseForks (NominalGod)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

theorem boundary {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply) :
    Boundary m w G ComponentOf := by
  obtain ⟨n, nominal⟩ := DirectRootSupply.godExists m w G ComponentOf
    (NominalGod G.InAct G.MoreIn G.CausesIn G.esse ComponentOf)
    hRoot hEM hPrior hGenus hExisting hEsse hApproach hBeing hTransfer hNoComponent
    (TermSenseForks4.nominalGodNamesDescribedPrinciple _ _ _ _ _)
  obtain ⟨x, root, necessary⟩ := hRoot
  have noCause (c : B) (ne : c ≠ x) (hc : G.CausesIn c x G.esse) : False := by
    have path := hEsse c x ne root.1 hc
    have source := ThinkingRootFork.actualOfPositiveGroundPath m w path
    exact ((DirectRootSupply.rootIff m w x).mpr root).2 c ⟨source.1, source.2, path⟩
  have eq : n = x := (hEM (n = x)).resolve_right fun ne =>
    noCause n ne (nominal.2.1 x (Ne.symm ne) (hExisting x root.1.2))
  subst x
  obtain ⟨top, all, each, remote, unique⟩ := nominal
  refine ⟨n, root, necessary, ⟨top, all, each, remote, unique⟩, ?_, ?_⟩
  · intro name
    exact ⟨fun h => h n top all each remote unique,
      fun hn y hy _ _ _ _ => (unique y hy).symm ▸ hn⟩
  · intro Composite
    constructor
    · intro h
      refine ⟨?_, fun y hy => h y hy.1⟩
      intro hn
      obtain ⟨c, ne, hc⟩ := h n hn
      exact noCause c ne hc
    · rintro ⟨simple, rest⟩ y hy
      rcases hEM (G.InAct y G.esse) with act | inactive
      · have ne : y ≠ n := by rintro rfl; exact simple hy
        exact ⟨n, Ne.symm ne, all y ne act⟩
      · exact rest y ⟨hy, inactive⟩

open TruthCore.Causality.WholeDescription.Control
open TruthCore.Causality.WorldwiseCompositeGround
open TruthCore.Causality.WorldwiseCompositeGround.Body
open TruthCore.Results.Causality.SharedOrigins (mixed mixedWhole mixedPower localBody twice)

/-- Every active non-whole is supported by the whole. -/
private theorem supports (w : World) (x : Body) (ne : x ≠ whole)
    (hx : mixed.ontic.ExistsAt w x) : mixed.grounds w whole x := by
  change existsAt false (localBody w x) at hx
  refine ⟨rfl, ?_⟩
  cases h : localBody w x with
  | whole => exact (ne ((twice w).injective h)).elim
  | atom c i =>
    rw [h] at hx
    have hc : c = false := hx
    subst c
    exact ⟨i, rfl⟩

/-- In the local nonempty subset order no atom has a proper part. -/
private theorem target (w : World) {p x : Body} (h : component w p x) : x = whole := by
  apply (twice w).injective
  change actualProperPart false (localBody w p) (localBody w x) at h
  change localBody w x = whole
  cases e : localBody w x with
  | whole => rfl
  | atom c i =>
    rw [e] at h
    obtain ⟨⟨hp, hx, sub⟩, ne⟩ := h
    obtain ⟨j, hj⟩ := (content (localBody w p)).property
    have eq : j = i := sub hj
    subst j
    apply False.elim
    apply ne
    have equal : (⟨localBody w p, hp⟩ : Actual false) = ⟨atom c i, hx⟩ := by
      refine le_antisymm sub ?_
      change ({i} : Set Bool) ⊆ (content (localBody w p)).val
      exact Set.singleton_subset_iff.mpr hj
    exact congrArg Subtype.val equal

private theorem inputs (w : World) : Inputs w := by
  have prior : SimplyPriorIsActualConcreteGround mixed w (frame w).PriorSimply := by
    intro c x _ hc
    have eq : c = whole := (twice w).injective hc.1
    subst c
    exact ⟨trivial, trivial, hc⟩
  have maximum : IsMaximumIn (frame w).InAct (frame w).MoreIn false whole :=
    ⟨⟨trivial, Or.inl rfl⟩, fun _ h => h.2.1 rfl⟩
  have only (x : Body) (hx : IsMaximumIn (frame w).InAct (frame w).MoreIn false x) :
      x = whole := by
    by_contra ne
    exact hx.2 whole ⟨rfl, ne, hx.1⟩
  refine ⟨⟨whole, ⟨⟨trivial, trivial⟩, ?_⟩, fun _ _ => trivial⟩, Classical.em, prior,
    ?_, fun _ hx => ⟨hx, Or.inl rfl⟩, DirectRootSupply.path mixed w (frame w) ?_,
    fun _ => ⟨whole, maximum⟩, fun _ _ h => ⟨h.1, Or.inl rfl⟩,
    fun _ _ _ _ _ h hx => ⟨h.1, hx⟩, ?_⟩
  · exact fun y h => WorldwiseCompositeGround.noIncomingWhole false (localBody w y) h.2.2
  · intro x hx y ne hy
    obtain rfl := only x hx
    exact ⟨supports w y ne hy.1, hy⟩
  · exact fun c x ne _ hc => prior c x ne hc.1
  · intro p x h first
    obtain rfl := target w h
    have ne : p ≠ whole := fun e => h.2 (congrArg (localBody w) e)
    exact ne (first whole (supports w p ne h.1.1)).symm

theorem tests : Control.Tests := by
  refine ⟨mixedPower.1, mixedWhole.2.2.2.2.1, mixedPower.2, ?_⟩
  intro w G
  have data := inputs w
  obtain ⟨root, em, prior, genus, existing, path, grades, being, transfer, noPart⟩ := data
  obtain ⟨n, hr, hn, nominal, names, bridge⟩ := boundary mixed w G (component w)
    root em prior genus existing path grades being transfer noPart
  have only (y : Body) (hy : ActualRoot mixed w y) : y = whole := by
    by_contra ne
    exact hy.2 whole ⟨trivial, trivial, supports w y ne hy.1.2⟩
  obtain rfl := only n hr
  obtain ⟨a, ha, pa, ga⟩ := mixedWhole.2.1 w true
  obtain ⟨b, hb, pb, _⟩ := mixedWhole.2.1 w false
  have comp : composite w whole := ⟨a, pa⟩
  have distinct : a ≠ b := by rintro rfl; cases ha.symm.trans hb
  have nontrivial : a ≠ whole := fun e => pa.2 (congrArg (localBody w) e)
  refine ⟨inputs w, hr, hn, nominal, names, comp, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨p, hp⟩
    obtain rfl := target w hp
    exact ⟨a, b, pa, pb, distinct⟩
  · refine ⟨a, b, pa, pb, ⟨rfl, nontrivial, pa.1.1, Or.inl rfl⟩,
      ⟨ga.2.2, pa.1.1, Or.inr ?_⟩, ?_⟩
    · rw [ha]; intro h; cases h
    · exact fun h => (h.2.resolve_left (by decide)) hb
  · exact fun h => hr.2 a (prior a whole nontrivial (h a whole pa))
  · rintro x ⟨p, hp⟩
    exact ⟨hp.1.2.1, Or.inl rfl⟩
  · intro Composite extendsParts
    have hc := extendsParts whole comp
    refine ⟨fun h => ((bridge Composite).mp h).1 hc, ?_⟩
    rintro P p good potency matter infinite eternal intellect will ⟨x, desc, _⟩
    obtain rfl := only x desc.1.1
    exact desc.2.2.2.1 hc

end TruthCore.Results.Causality.WholeDescription
