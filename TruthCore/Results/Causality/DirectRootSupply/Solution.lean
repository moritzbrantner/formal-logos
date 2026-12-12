module

public import TruthCore.Causality.DirectRootSupply
public import TruthCore.Results.Causality.ThinkingRootFork.Solution
public import TruthCore.Results.Causality.PopulationPaths.Applications
public import TruthCore.Results.Explanation.ProducerRoot.Solution

@[expose] public section

namespace TruthCore.Results.Causality.DirectRootSupply
open TruthCore.Causality.DirectRootSupply
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.CompactSuppliers (NecessarySupply)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

theorem path {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (h : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse) :
    EsseCauseHasPath m w G := by
  exact fun c x ne hx hc => .single (h c x ne hx hc)

theorem supply {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse) :
    NecessarySupply m w := by
  obtain ⟨n, hr, hn⟩ := hRoot
  obtain ⟨_, _, common⟩ := TruthCore.Causality.DirectEsseRootRoute.necessaryRootCommonGround
    m w (fun x (_ : Unit) => G.InAct x G.esse) (fun (_ : Unit) => G.MoreIn G.esse)
    (fun c x (_ : Unit) => G.CausesIn c x G.esse) () n hr hn hEM (fun _ => hGenus)
    hExisting hEsse (fun _ => hApproach)
  rintro x hx _ ⟨y, hy⟩
  exact ⟨n, common x hx (by rintro rfl; exact hr.2 y hy), hn⟩

open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.EsseCausePriority (ActualEsseCausePriority)

theorem directOfPriority {W B V T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame V B T R)
    (priority : ActualEsseCausePriority m w G.CausesIn G.esse G.PriorSimply)
    (immediate : SimplyPriorIsActualConcreteGround m w G.PriorSimply) :
    EsseCauseIsActualConcreteGround m w G.CausesIn G.esse :=
  fun c x ne hx hc => immediate c x ne (priority c x ne hx hc)

theorem rootIff {W B : Type} (m : Profile W B) (w : W) (x : B) :
    ActualRoot (paths m) w x ↔ ActualRoot m w x := by
  constructor
  · exact fun h => ⟨h.1, fun y hy => h.2 y ⟨hy.1, hy.2.1, .single hy⟩⟩
  · intro h
    refine ⟨h.1, fun c hc => ?_⟩
    obtain ⟨y, _, edge⟩ := Relation.TransGen.tail'_iff.mp hc.2.2
    exact h.2 y edge

theorem viaPaths {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround (paths m) w G.PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    GodExists IsGod := by
  obtain ⟨n, hr, hn⟩ := hRoot
  refine TruthCore.Results.Explanation.ProducerRoot.godExists (paths m) w
    G.InAct G.MoreIn G.CausesIn G.esse G.PriorSimply ComponentOf IsGod
    ⟨n, (rootIff m w n).mpr hr, hn⟩ hEM hPrior hGenus hExisting ?_ hApproach
    hBeing hTransfer hNoComponent hFull
  intro c x ne hx hc
  have p := hEsse c x ne hx hc
  have a := TruthCore.Results.Causality.ThinkingRootFork.actualOfPositiveGroundPath m w p
  exact ⟨a.1, a.2, p⟩

theorem godExists {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    GodExists IsGod := by
  refine viaPaths m w G ComponentOf IsGod hRoot hEM ?_ hGenus hExisting hEsse hApproach
    hBeing hTransfer hNoComponent hFull
  intro y x ne hy
  have edge := hPrior y x ne hy
  exact ⟨edge.1, edge.2.1, .single edge⟩

open TruthCore.Causality.DirectRootSupply.Control
open TruthCore.Causality.RetainedGround.Model (Role fork link)
open TruthCore.Causality.RetainedGround.Model.Role

private theorem edge {c x : Role} (h : link c x) : ActualConcreteGround fork none c x := by
  have present (z : Role) : fork.ontic.ExistsAt none z := by
    cases z with
    | middle _ => exact Or.inl rfl
    | _ => exact trivial
  exact ⟨trivial, present c, present c, present x, h⟩

private theorem reach {via : Bool} {c x : Role} (h : scope via c x) :
    Relation.TransGen (ActualConcreteGround fork none) c x := by
  rcases h with h | ⟨_, rfl, rfl⟩
  · exact .single (edge h)
  · exact .tail (.single (edge (x := middle false) trivial)) (edge trivial)

private theorem top {a b : Bool} {x : Role}
    (h : IsMaximumIn (frame a b).InAct (frame a b).MoreIn false x) : x = source := by
  by_contra ne
  exact h.2 source ⟨rfl, ne, Or.inl rfl⟩

private theorem highest (a b : Bool) :
    IsMaximumIn (frame a b).InAct (frame a b).MoreIn false source :=
  ⟨Or.inl rfl, fun _ h => h.2.1 rfl⟩

private theorem other (a b : Bool) :
    Other (frame a b) (if a then named else emptyName) := by
  refine ⟨fun _ _ => Or.inl rfl, fun _ _ _ _ h => reach h.1, fun _ => ⟨source, highest a b⟩,
    fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ h hx => ⟨h.1, hx⟩, ?_, ?_⟩
  · rintro p x ⟨rfl, _⟩ first
    cases first source (Or.inl trivial)
  · intro m hm universal _ _ _
    obtain rfl := top hm
    cases a with
    | true => exact rfl
    | false =>
      rcases (universal recipient (by decide) (Or.inl rfl)).1 with h | ⟨h, _⟩ <;> cases h

private theorem universal (b : Bool) : Genus (frame true b) := by
  intro m hm x ne hx
  obtain rfl := top hm
  refine ⟨?_, hx⟩
  cases x with
  | source => exact (ne rfl).elim
  | middle _ => exact Or.inl trivial
  | recipient => exact Or.inr ⟨rfl, rfl, rfl⟩

private theorem immediate (b : Bool) :
    SimplyPriorIsActualConcreteGround fork none (frame b false).PriorSimply := by
  rintro _ _ _ (h | ⟨h, _⟩)
  · exact edge h
  · cases h

theorem tests : Control.Tests := by
  obtain ⟨_, _, _, _, root, _, _, _, _, _, _, _, missing⟩ :=
    TruthCore.Results.Causality.PopulationPaths.alternatingPaths
  have fail (b : Bool) : ¬ Direct (frame true b) := by
    obtain ⟨he, _, ha, _⟩ := other true b
    exact fun direct => missing (supply fork none (frame true b) root Classical.em
      (universal b) he direct ha)
  have both (b : Bool) : Priority (frame b b) := fun _ _ _ _ h => h.1
  have via : SimplyPriorIsActualConcreteGround (paths fork) none (frame true true).PriorSimply := by
    intro c x _ h
    have p := reach h
    have a := TruthCore.Results.Causality.ThinkingRootFork.actualOfPositiveGroundPath fork none p
    exact ⟨a.1, a.2, p⟩
  refine ⟨Classical.em, root, missing,
    ⟨other true false, universal false, immediate true,
      fun h => fail false (directOfPriority fork none (frame true false) h (immediate true)),
      fail false, ?_⟩,
    ⟨other true true, universal true, via, both true, fail true,
      fun h => fail true (directOfPriority fork none (frame true true) (both true) h), ?_⟩,
    ⟨other false false, ?_, immediate false, both false,
      directOfPriority fork none (frame false false) (both false) (immediate false),
      fun ⟨_, h⟩ => h⟩⟩
  · obtain ⟨e, p, a, b, t, n, f⟩ := other true false
    exact godExists fork none (frame true false) part named root Classical.em (immediate true)
      (universal false) e p a b t n f
  · obtain ⟨e, p, a, b, t, n, f⟩ := other true true
    exact viaPaths fork none (frame true true) part named root Classical.em via
      (universal true) e p a b t n f
  · intro h
    rcases (h source (highest false false) recipient (by decide) (Or.inl rfl)).1 with
      h | ⟨h, _⟩ <;> cases h

end TruthCore.Results.Causality.DirectRootSupply
