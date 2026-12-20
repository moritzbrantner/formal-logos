module

public import TruthCore.Causality.RetainedGround
public import TruthCore.Results.Causality.ActualCommonRoot.Solution
public import TruthCore.Results.Causality.NecessarySupportCoverage.Solution
public import TruthCore.Logic.RootDescent

@[expose] public section

namespace TruthCore.Results.Causality.RetainedGround
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualGroundingWF)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.Round2ExistenceAct (ActOfEsseSufficesForExistenceAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (DeDicto)
open TruthCore.Causality.RetainedGround
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.ConcreteExistentialSupply (graph)
open TruthCore.Causality.SubtractionArgument (NoNewcomer)
open TruthCore.Results.Causality.NecessarySupportCoverage (wf_of_rank)
open TruthCore.Logic.RootDescent (acc_exists_minimal)

theorem noNew {W B T R : Type} (m : Profile W B) (w : W) (G : GradesFrame W B T R)
    (hAct : Across m w G)
    (hHere : ActOfEsseSufficesForExistenceAt m.ontic G.InAct G.esse w) :
    ∀ v, m.ontic.frame.access w v → NoNewcomer m w v :=
  fun v hv x hx => ⟨hx.1, hHere x (hAct v hv x hx.2)⟩

theorem shared {W B T R : Type} (m : Profile W B) (w : W) (G : GradesFrame W B T R)
    (hPop : DeDicto m.ontic.frame (ConcretePresence m) w)
    (hAct : Across m w G)
    (hHere : ActOfEsseSufficesForExistenceAt m.ontic G.InAct G.esse w) :
    Shared m w := by
  intro v hv
  obtain ⟨x, hx⟩ := hPop v hv
  exact ⟨x, noNew m w G hAct hHere v hv x hx, hx.2⟩

theorem start {W B : Type} (m : Profile W B) (w : W)
    (hShared : Shared m w) (hWF : ActualGroundingWF m w) : SharedStart m w := by
  intro v hv
  obtain ⟨x, hx, h⟩ := hShared v hv
  exact ⟨⟨x, hx⟩, h, hWF.apply _⟩

theorem overlap {W B : Type} (m : Profile W B) (w : W)
    (hStart : SharedStart m w) : Shared m w := by
  intro v hv
  obtain ⟨x, hx, _⟩ := hStart v hv
  exact ⟨x.val, x.property, hx⟩

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hUnique : UniqueActualRootAt m w) (hStart : SharedStart m w)
    (hKeep : Retention m w) : NecessaryActualRootAt m w := by
  obtain ⟨r, hr, hu⟩ := hUnique
  refine ⟨r, hr, ?_⟩
  intro v hv
  obtain ⟨x, hx, ha⟩ := hStart v hv
  obtain ⟨z, hz, minimal⟩ :=
    acc_exists_minimal (P := fun y : {x // ActualConcrete m w x} => m.ontic.ExistsAt v y.val)
      (fun _ _ => Classical.em _) ha hx
  have root : ActualRoot m w z.val := by
    refine ⟨z.property, ?_⟩
    intro y hy
    obtain ⟨b, hb, hvb⟩ := hKeep z.val z.property ⟨y, hy⟩ v hv hz
    exact minimal ⟨b, hb.1, hb.2.1⟩ hb.2.2 hvb
  exact hu z.val root ▸ hz

theorem comparisons : Comparisons := by
  refine ⟨?_, fun _ _ _ _ m w G => noNew m w G, ?_⟩
  · intro W B m w common
    have hu := ActualCommonRoot.uniqueRoot m w common
    refine ⟨?_, fun ⟨hs, hk⟩ => necessary m w hu hs hk⟩
    obtain ⟨r, hr, covers⟩ := common
    rintro ⟨n, hn, hNec⟩
    have eq : n = r := by
      rcases covers n hn.1 with h | h
      · exact h
      · exact (hn.2 r h).elim
    subst n
    constructor
    · intro v hv
      refine ⟨⟨r, hr.1⟩, hNec v hv, Acc.intro _ ?_⟩
      intro y hy
      exact (hr.2 y.val ⟨y.property.1, y.property.2, hy⟩).elim
    · rintro x hx ⟨b, hb⟩ v hv _
      rcases covers x hx with h | h
      · subst x
        exact (hr.2 b hb).elim
      · exact ⟨r, h, hNec v hv⟩
  · exact fun _ _ _ _ _ _ _ h h' x hx v hv => h' v hv x (h x hx)

open Model Model.Role

private def rank : Role → Nat
  | source => 0
  | middle _ => 1
  | recipient => 2

theorem alternation : Model.Alternation := by
  have wf : ActualGroundingWF fork none := by
    apply wf_of_rank _ (fun x => rank x.val)
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨_, _, h⟩
    cases a <;> cases b <;> simp_all [link, rank]
  have atMiddle (v : Option Bool) : ∃ y, ActualConcreteGround fork v y recipient := by
    have h : present v (middle (v.getD false)) := by
      cases v <;> simp [present]
    exact ⟨middle (v.getD false), trivial, h, h, trivial, trivial⟩
  have unique : UniqueActualRootAt fork none := by
    refine ⟨source, ⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
    · rintro y ⟨_, _, _, _, h⟩
      cases y <;> cases h
    · intro x hx
      cases x with
      | source => rfl
      | middle b => exact (hx.2 source ⟨trivial, trivial, trivial, Or.inl rfl, trivial⟩).elim
      | recipient =>
        obtain ⟨y, hy⟩ := atMiddle none
        exact (hx.2 y hy).elim
  have sh : Shared fork none := fun _ _ => ⟨source, ⟨trivial, trivial⟩, trivial⟩
  have keep : Retention fork none := by
    rintro x hx ⟨y, _, _, _, _, h⟩ v _ _
    cases x with
    | source => cases y <;> cases h
    | middle b => exact ⟨source, ⟨trivial, trivial, trivial, Or.inl rfl, trivial⟩, trivial⟩
    | recipient =>
      obtain ⟨b, _, hb, _, _, ht⟩ := atMiddle v
      have hp : present none b := by cases b <;> simp [present]
      exact ⟨b, ⟨trivial, hp, hp, trivial, ht⟩, hb⟩
  refine ⟨wf, unique, sh, keep, necessary fork none unique (start fork none sh wf) keep,
    fun _ _ => trivial, ?_, atMiddle⟩
  rintro y ⟨_, _, _, _, hy⟩ hn
  cases y with
  | middle b =>
    have h : present (some (!b)) (middle b) := hn _ trivial
    cases b <;> simp [present] at h
  | _ => cases hy

private theorem pairShared (b : Bool) : Shared (pair b) none := by
  intro v _
  refine ⟨v.getD false, ⟨trivial, Or.inl rfl⟩, ?_⟩
  cases v <;> simp [pair, table]

private theorem pairWF (b : Bool) : ActualGroundingWF (pair b) none := by
  apply wf_of_rank _ (fun x => if x.val then 0 else 1)
  rintro ⟨a, _⟩ ⟨c, _⟩ ⟨_, _, _, ha, hc⟩
  change (if a then 0 else 1) < (if c then 0 else 1)
  change a = true at ha
  change c = false at hc
  rw [ha, hc]
  exact Nat.zero_lt_one

private theorem pairNo (b : Bool) : ¬ NecessaryActualRootAt (pair b) none := by
  rintro ⟨x, _, hn⟩
  have absent := hn (some (!x)) trivial
  cases x <;> simp [pair, table] at absent

theorem omissions : Model.Omissions := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨wf_of_rank _ (fun _ => 0) (fun _ _ h => h.2.2.elim),
      ⟨false, ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩, fun _ h => h.1.2.symm⟩,
      ?_, fun v _ => ⟨v, trivial, rfl⟩, ?_, ?_⟩
    · rintro _ _ ⟨_, h⟩
      exact h.2.2.2.2.elim
    · intro h
      obtain ⟨x, ⟨_, hx⟩, hx'⟩ := h true trivial
      exact Bool.false_ne_true (hx.trans hx'.symm)
    · rintro ⟨x, hx, hn⟩
      exact Bool.false_ne_true (hx.1.2.trans (hn true trivial).symm)
  · have roots (x : Bool) : ActualRoot (pair false) none x :=
      ⟨⟨trivial, Or.inl rfl⟩, fun _ h => Bool.false_ne_true h.2.2.2.2.1⟩
    refine ⟨pairWF false, pairShared false, ?_, ?_, pairNo false⟩
    · rintro x _ ⟨y, hy⟩
      exact ((roots x).2 y hy).elim
    · rintro ⟨n, _, u⟩
      exact Bool.false_ne_true ((u false (roots false)).trans (u true (roots true)).symm)
  · have edge : ActualConcreteGround (pair true) none true false :=
      ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, rfl⟩
    refine ⟨pairWF true, pairShared true, ⟨true, ⟨⟨trivial, Or.inl rfl⟩, ?_⟩, ?_⟩, ?_, pairNo true⟩
    · intro _ h
      exact (Ne.symm Bool.false_ne_true) h.2.2.2.2.2.2
    · rintro (_|_) h
      · exact (h.2 true edge).elim
      · rfl
    · intro h
      obtain ⟨y, hy, hv⟩ := h false ⟨trivial, Or.inl rfl⟩ ⟨true, edge⟩
        (some false) trivial (Or.inr rfl)
      have eq : y = true := hy.2.2.2.2.2.1
      subst y
      simp [pair, table] at hv
  · have sharedC : Shared chain false :=
      fun _ _ => ⟨some 0, ⟨trivial, Or.inl rfl⟩, Or.inr nofun⟩
    have common : TruthCore.Causality.ActualCommonRoot.ActualCommonRootAt chain false := by
      refine ⟨none, ⟨⟨trivial, Or.inl rfl⟩, ?_⟩, ?_⟩
      · rintro y ⟨_, _, _, _, (⟨_, h⟩ | ⟨_, _, h⟩)⟩
        · exact h rfl
        · cases h
      · rintro (_|n) _
        · exact Or.inl rfl
        · exact Or.inr ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, nofun⟩⟩
    have unique := ActualCommonRoot.uniqueRoot chain false common
    have keep : Retention chain false := by
      rintro (_|n) _ ⟨y, hy⟩ v _ _
      · rcases hy.2.2.2.2 with ⟨_, h⟩ | ⟨_, _, h⟩
        · exact (h rfl).elim
        · cases h
      · exact ⟨some (n+1), ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inr ⟨n, rfl, rfl⟩⟩, Or.inr nofun⟩
    have neg : ¬ NecessaryActualRootAt chain false := by
      rintro ⟨(_|n), hr, hn⟩
      · exact (hn true trivial).elim (Ne.symm Bool.false_ne_true) (fun h => h rfl)
      · exact hr.2 none ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, nofun⟩⟩
    have bad : ¬ SharedStart chain false := fun h => neg (necessary chain false unique h keep)
    exact ⟨sharedC, common, unique, keep, bad, fun h => bad (start _ _ sharedC h), neg⟩

end TruthCore.Results.Causality.RetainedGround
