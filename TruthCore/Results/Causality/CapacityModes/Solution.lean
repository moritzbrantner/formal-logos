module

public import TruthCore.Causality.CapacityModes
public import TruthCore.Results.Causality.PerfectRootPositiveIntellectWill.Solution

@[expose] public section
namespace TruthCore.Results.Causality.CapacityModes
open TruthCore.Causality.CapacityModes
open TruthCore.Causality.TermSenseForks (ActFrame)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.DirectEsseRootPerfectionGoodness
open TruthCore.Causality.RootPositiveIntellectWill
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

theorem derive {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (GoodIn : B → R → Prop) (MoreIn : R → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm HasIntellect HasWill : B → Prop)
    (F : ActFrame B R) (A : Set R → Prop) (i v : R)
    (hPerfect : NecessaryPerfectRootAt m w p.InAct MoreIn p.esse)
    (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn p.InAct)
    (hTransfer : UniversalCauseTransfersPerfections p.InAct p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hMode : Inclusive p.InAct F)
    (hExamples : Examples m w F i v HasIntellect HasWill)
    (hGain : GainVisible m w p.InAct F A)
    (hInclude : CanInclude m w p.InAct F A i v) :
    NecessaryPositiveRootIntellectWillAt m w p GoodIn MoreIn PriorSimply ComponentOf
      Composite MatterForm HasIntellect HasWill := by
  obtain ⟨n, hn⟩ := hPerfect
  have full := hn.2.2.2.2
  have possess (r : R) (hr : r = i ∨ r = v)
      (ex : ∃ x, TruthCore.Causality.NecessaryRootFork.ActualConcrete m w x ∧
        F.InActFormally x r) : F.InActFormally n r := by
    obtain ⟨x, _, hx⟩ := ex
    have haveAct := full x r ((hMode x r).mpr (.inl hx))
    rcases (hMode n r).mp haveAct with hf | hv
    · exact hf
    obtain ⟨q, ⟨ha, hb⟩, keep, add⟩ := hInclude n hn.1 r hr hv
    apply hGain n hn.1 q ha keep _ add
    intro s hs
    obtain ⟨y, hy⟩ := hb s hs
    exact full y s hy
  have intellect := hExamples.2.2.1 n (possess i (.inl rfl) hExamples.1)
  have will := hExamples.2.2.2 n (possess v (.inr rfl) hExamples.2.1)
  -- Reuse the structural proof by restricting its two auxiliary predicates
  -- to actual roots. Both have already been proved for every such root.
  have atRoots (x : B) (hx : ActualRoot m w x) : HasIntellect x ∧ HasWill x :=
    (hn.2.2.1 x hx).symm ▸ And.intro intellect will
  obtain ⟨a, hp, hg, he, hs, hf, hm, hr, hi, hw⟩ :=
    PerfectRootPositiveIntellectWill.derive m w p GoodIn MoreIn PriorSimply ComponentOf
      Composite MatterForm (fun x => ActualRoot m w x → HasIntellect x)
      (fun x => ActualRoot m w x → HasWill x)
      ⟨n, hn⟩ hEM hGenus hEsse hBeing hGoodness hTransfer hUniting hKinds hPrior hNoComponent
      (fun x _ _ hx => (atRoots x hx).1) (fun x _ hx => (atRoots x hx).2)
  exact ⟨a, hp, hg, he, hs, hf, hm, hr, hi hp.1, hw hp.1⟩

theorem comparison : Comparison := by
  intro W B R m w act F A h
  constructor
  · rintro gain n hn r ⟨miss, q, ⟨ha, hb⟩, keep, add⟩
    apply miss
    apply gain n hn q ha keep _ add
    intro s hs
    obtain ⟨x, hx⟩ := hb s hs
    exact h n hn x s hx
  · intro noGap n hn q ha keep covered r hr
    exact Classical.byContradiction fun miss =>
      noGap n hn r ⟨miss, q, ⟨ha, fun s hs => ⟨n, covered s hs⟩⟩, keep, hr⟩

open Control Control.Kind
open TruthCore.Causality.SourceGrades.Control (world)

theorem exclusive (i v : Prop) (x : Nat) (r : Kind)
    (h : (modes i v).InActVirtually x r) : ¬ (modes i v).InActFormally x r := h.2.2

theorem tests : Control.Tests := by
  have root : ActualRoot world () 0 := ⟨⟨trivial, trivial⟩, fun _ h => h.2.2.2.2 rfl⟩
  have only (x : Nat) (hx : ActualRoot world () x) : x = 0 :=
    Classical.byContradiction fun ne => hx.2 0 ⟨trivial, trivial, rfl, rfl, ne⟩
  have allGiven (r : Kind) (hr : given r) : ∃ y, cause 0 y r :=
    ⟨1, rfl, by decide, hr⟩
  have full : ∀ r : Kind, act 0 r := fun _ => .inl rfl
  refine ⟨root, fun _ r _ => full r, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c _ x r _ ⟨rfl, ne, _⟩ (eq | g)
    · contradiction
    · exact ⟨rfl, ne, g⟩
  · exact fun _ _ _ hc _ => Or.inl hc.1
  · intro i v
    have covers (r : Kind) (hr : given r) : (modes i v).InActFormallyOrVirtually 0 r := by
      by_cases h : formal i v 0 r
      · exact .inl h
      · exact .inr ⟨rfl, allGiven r hr, h⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x r
      constructor
      · rintro (rfl | g)
        · by_cases hr : given r
          · exact covers r hr
          · have eq : r = source := Classical.byContradiction hr
            subst r
            exact .inl rfl
        · by_cases hx : x = 0
          · subst x
            exact covers r g
          · left
            cases r
            · trivial
            · exact (g rfl).elim
            · exact Or.inl hx
            · exact Or.inl hx
      · rintro (h | ⟨_, ⟨y, h⟩, _⟩)
        · cases r
          · exact .inr (by unfold given; decide)
          · exact .inl h
          · exact .inr (by unfold given; decide)
          · exact .inr (by unfold given; decide)
        · exact .inl h.1
    · exact ⟨⟨1, ⟨trivial, trivial⟩, Or.inl (by decide)⟩,
        ⟨1, ⟨trivial, trivial⟩, Or.inl (by decide)⟩, fun _ => id, fun _ => id⟩
    · exact fun _ _ _ _ _ => ⟨Set.univ, ⟨trivial, fun r _ => ⟨0, full r⟩⟩,
        Set.subset_univ _, trivial⟩
    · constructor
      · intro h
        have f := h 0 root Set.univ trivial (Set.subset_univ _) (fun r _ => full r)
        exact ⟨Or.resolve_left (f (show understanding ∈ Set.univ from trivial))
          (fun ne => ne rfl), Or.resolve_left (f (show choice ∈ Set.univ from trivial))
          (fun ne => ne rfl)⟩
      · rintro ⟨hi, hv⟩ x hx q _ _ _ r _
        cases r
        · exact True.intro
        · exact only x hx
        · exact Or.inr hi
        · exact Or.inr hv
  · intro x hx q hq keep _ r hr
    have ban := hq (keep (show (modes False False).InActFormally x source from only x hx))
    cases r
    · exact True.intro
    · exact only x hx
    · exact (ban.1 hr).elim
    · exact (ban.2 hr).elim
  · intro add
    obtain ⟨q, ⟨hq, _⟩, keep, hu⟩ := add 0 root understanding (.inl rfl)
      ⟨rfl, allGiven _ (by unfold given; decide), fun h => h.elim (fun ne => ne rfl) id⟩
    exact (hq (keep (show (modes False False).InActFormally 0 source from rfl))).1 hu

end TruthCore.Results.Causality.CapacityModes
