module

public import TruthCore.Causality.SourceGrades
public import TruthCore.Results.Causality.MaximumCausation.Solution

@[expose] public section
namespace TruthCore.Results.Causality.SourceGrades
open TruthCore.Causality.SourceGrades
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.DeiFiliusAttributeField (IsCreatorOfAll ExcessInBeingIsExcessInAct)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

open TruthCore.Causality.ActualCommonRoot (ActualCommonRootAt)

open TruthCore.Causality.NecessaryRootFork (ActualRoot)

/-- The same path argument serves both conclusions. No maximality or
grade comparison is needed to start it. -/
theorem supply {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (s : B) (hs : ActualRoot m w s)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p)) :
    IsCreatorOfAll p.InAct p.CausesIn p.esse s := by
  let node : {x // p.InAct x p.esse} := ⟨s, hExisting s hs.1.2⟩
  have source : (graph p).Source node := by
    rintro ⟨c, h⟩
    exact hs.2 _ (hEsse c.val s h.1 hs.1 h.2.2.2)
  intro x ne hx
  have route := SourceWitness.path_to_source (graph p) hConnect
    (MaximumCausation.confluence p hCompose hFork) node source ⟨x, hx⟩
  have path := (TruthCore.Causality.finiteCausalPath_iff_reflTransGen _ _ _).mp route
  exact (MaximumCausation.collapse p hCompose path (Ne.symm ne)).2.2.2

/-- The selected source possesses every represented actuality, before
any ranking is introduced. -/
theorem perfectAt {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (s : B) (hs : ActualRoot m w s)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p))
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse) :
    IsPerfect p.InAct s := by
  classical
  have all := supply m w p s hs hExisting hEsse hCompose hConnect hFork
  intro x r hx
  by_cases eq : x = s
  · exact eq ▸ hx
  · exact hPreexist s x r (all x eq (hBeing x r hx)) hx

theorem common {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (hRoot : ActualRootExistsAt m w)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p)) :
    ActualCommonRootAt m w := by
  classical
  obtain ⟨s, hs⟩ := hRoot
  have all := supply m w p s hs hExisting hEsse hCompose hConnect hFork
  refine ⟨s, hs, fun x hx => ?_⟩
  by_cases eq : x = s
  · exact Or.inl eq
  · exact Or.inr (hEsse s x (Ne.symm eq) hx (all x eq (hExisting x hx.2)))

/-- The excess argument used in DeiFiliusAttributeField.nineGiveDeiFilius,
restricted to the perfection and esse hypotheses. -/
theorem maximalOfPerfect {B R : Type} {act : B → R → Prop}
    {more : R → B → B → Prop} {e : R} {x : B}
    (excess : ExcessInBeingIsExcessInAct act more e)
    (hx : act x e) (hp : IsPerfect act x) : IsMaximumIn act more e x := by
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨r, hr, lack⟩ := excess y x hy
  exact lack (hp y r hr)

theorem maximal {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R) (MoreIn : R → B → B → Prop)
    (hRoot : ActualRootExistsAt m w)
    (hExisting : ExistingInActAt m.ontic p.InAct p.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p))
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hPreexist : PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse)
    (hExcess : ExcessInBeingIsExcessInAct p.InAct MoreIn p.esse) :
    GradesToMaximumAtBeing p.InAct MoreIn p.esse := by
  obtain ⟨s, hs⟩ := hRoot
  have perfect := perfectAt m w p s hs hExisting hEsse hCompose hConnect hFork hBeing hPreexist
  exact fun _ => ⟨s, maximalOfPerfect hExcess (hExisting s hs.1.2) perfect⟩

theorem criterion : Criterion := by
  classical
  intro B R act cause e s he hp hAll hNone
  constructor
  · rintro ⟨more, excess, exclude⟩ x hx
    have maximum := maximalOfPerfect excess (hx s e he) hx
    by_contra ne
    exact exclude x maximum s (Ne.symm ne) (hAll x ne maximum.1)
  · intro only
    refine ⟨fun r y x => r = e ∧ y = s ∧ x ≠ s, ?_, ?_⟩
    · rintro _ x ⟨_, rfl, ne⟩
      by_contra missing
      apply ne
      apply only x
      intro y r hy
      by_contra h
      exact missing ⟨r, hp y r hy, h⟩
    · intro x hx
      have eq : x = s := by
        by_contra ne
        exact hx.2 s ⟨rfl, rfl, ne⟩
      exact eq.symm ▸ hNone

open TruthCore.Causality.SourceGrades.Control
open TruthCore.Causality.RootPositiveIntellectWillControl (profile)

private theorem structureOfStar (shared : Bool) : Common (star shared) := by
  have maximum : IsMaximumIn (star shared).InAct top false 0 :=
    ⟨Or.inl rfl, fun _ h => h.2.2 rfl⟩
  have genus : MaximumInBeingCausesAllBeingsReading
      (star shared).InAct top (star shared).CausesIn false := by
    intro c hc x ne _
    have eq : c = 0 := by
      by_contra h
      exact hc.2 0 ⟨rfl, rfl, h⟩
    subst c
    exact ⟨rfl, rfl, ne⟩
  obtain ⟨connected, join⟩ := MaximumCausation.converse (star shared) top 0 maximum genus
  refine ⟨⟨0, ⟨trivial, trivial⟩, fun _ h => h.2.2.2.2 rfl⟩, fun _ _ => Or.inl rfl,
    fun _ _ _ _ h => ⟨trivial, trivial, h⟩, ?_, connected, join,
    fun _ _ _ => Or.inl rfl, ?_⟩
  · exact fun _ _ _ _ h k => (h.2.2 k.2.2.2.2.1).elim
  · exact fun _ _ _ h _ => Or.inr (Or.inl h.2.1)

/-- A second perfect bearer with a distinct cause already suffices
for failure, without any information about all the other bearers. -/
private theorem impossible {B R : Type} (act : B → R → Prop) (cause : B → B → R → Prop)
    (e : R) (c x : B) (ne : c ≠ x) (caused : cause c x e) (hx : act x e)
    (hp : IsPerfect act x) : ¬ Compatible act cause e := by
  rintro ⟨more, excess, exclude⟩
  exact exclude x (maximalOfPerfect excess hx hp) c ne caused

theorem tests : Control.Tests := by
  obtain ⟨root, act, ground, comp, conn, join, being, pre⟩ := structureOfStar false
  have excess : ExcessInBeingIsExcessInAct (star false).InAct top false := by
    rintro y x ⟨_, rfl, ne⟩
    exact ⟨true, Or.inr (Or.inl rfl),
      fun h => h.elim (by decide) (fun d => d.elim ne (by decide))⟩
  refine ⟨structureOfStar false, structureOfStar true, excess, ?_,
    maximal world () (star false) top root act ground comp conn join being pre excess,
    impossible _ _ _ 0 1 (by decide) ⟨rfl, rfl, by decide⟩ (Or.inl rfl)
      (fun _ _ _ => Or.inr (Or.inr rfl)), ?_, ?_,
    impossible _ _ _ TransferRole.source .recipient (by decide)
      (Or.inl ⟨rfl, by decide⟩) trivial (fun _ _ _ => trivial)⟩
  · intro x hx _ _ hc
    exact hx.2 0 ⟨rfl, rfl, hc.2.2⟩
  · intro x hx
    exact (hx.2 (x+1) ⟨rfl, Nat.lt_succ_self x⟩).elim
  · intro approach
    obtain ⟨x, hx⟩ := approach ⟨1, 0, rfl, Nat.zero_lt_one⟩
    exact hx.2 (x+1) ⟨rfl, Nat.lt_succ_self x⟩

end TruthCore.Results.Causality.SourceGrades
