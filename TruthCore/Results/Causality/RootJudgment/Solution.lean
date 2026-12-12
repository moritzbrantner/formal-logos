module

public import TruthCore.Causality.RootJudgment

@[expose] public section

namespace TruthCore.Results.Causality.RootJudgment
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentDependence (DependentComponents)
open TruthCore.Alternatives.NameApplicationTransfer (FullDescriptorExists)
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.RootJudgment.Test
open TruthCore.Results.Causality.RootSupplyInterface
  (wholeRosterIsInhabitedRootNotAbsent wholeRosterOfActualRootExists)

theorem specialize (B : Type) (em : ExcludedMiddle) : StableIdentity B := by
  intro x y nn
  exact (em (x = y)).resolve_right nn

/-- A finite disjunction of settled instances is settled. List membership
is used via its constructors, with no global decision principle. -/
private theorem search {B : Type} (l : List B) (p : B → Prop)
    (test : ∀ x ∈ l, p x ∨ ¬ p x) :
    (∃ x ∈ l, p x) ∨ (∀ x ∈ l, ¬ p x) := by
  induction l with
  | nil => exact .inr (fun _ h => nomatch h)
  | cons a t ih =>
    rcases test a (.head _) with yes | no
    · exact .inl ⟨a,.head _,yes⟩
    rcases ih (fun x hx => test x (.tail a hx)) with ⟨x,hx,h⟩ | rest
    · exact .inl ⟨x,.tail a hx,h⟩
    · right
      intro x hx
      cases hx with
      | head => exact no
      | tail _ h => exact rest x h

theorem checkedRoot {W B : Type} (m : Profile W B) (w : W)
    (pop : InhabitedConcreteAt m.ontic m.concrete w) (weak : WholeRosterNotTrapped m w)
    (check : Inspected m w) : ActualRootExistsAt m w := by
  obtain ⟨l, exactList, edge⟩ := check
  have each : ∀ x ∈ l, ActualRoot m w x ∨ ¬ ActualRoot m w x := by
    intro x hx
    rcases search l (fun y => m.grounds w y x) (edge x hx) with ⟨y,hy,g⟩ | no
    · exact .inr fun root => root.2 y ⟨((exactList y).mp hy).1, ((exactList y).mp hy).2, g⟩
    · exact .inl ⟨(exactList x).mp hx, fun y h =>
        no y ((exactList y).mpr ⟨h.1,h.2.1⟩) h.2.2⟩
  rcases search l (ActualRoot m w) each with ⟨x,_,root⟩ | none
  · exact ⟨x,root⟩
  · apply False.elim
    apply (wholeRosterIsInhabitedRootNotAbsent m w).mp weak pop
    exact fun ⟨x,h⟩ => none x ((exactList x).mpr h.1) h

theorem description {W B T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame W B T R) (part : B → B → Prop)
    (root : ActualRootExistsAt m w) (stable : StableIdentity B)
    (genus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (act : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (dep : DependentComponents G part) :
    FullDescriptorExists G.InAct G.MoreIn G.CausesIn G.esse part := by
  obtain ⟨s, hs⟩ := root
  have here := act s hs.1.2
  have no : ¬ TruthCore.Mereology.UniversalFusionBoundary.DistinctCause (fun c y => G.CausesIn c y G.esse) s :=
    fun ⟨y,ne,h⟩ => hs.2 y (ground y s ne hs.1 h)
  have unique : ∀ y, IsMaximumIn G.InAct G.MoreIn G.esse y → y = s := by
    intro y top
    exact stable y s fun ne => no ⟨y,ne,genus y top s (Ne.symm ne) here⟩
  have max : IsMaximumIn G.InAct G.MoreIn G.esse s := by
    refine ⟨here, fun y more => ?_⟩
    obtain ⟨z,top⟩ := grades ⟨y,s,more⟩
    exact top.2 y ((unique z top).symm ▸ more)
  have all := genus s max
  refine ⟨s,max,all,?_,(ComponentDependence.exactScope G part s here no all).mp dep,unique⟩
  exact fun x r ne h => transfer s all x r ne (all x ne (being x r h)) h

theorem named {B R : Type} (act : B → R → Prop) (more : R → B → B → Prop)
    (cause : B → B → R → Prop) (esse : R) (part : B → B → Prop) (name : B → Prop)
    (desc : FullDescriptorExists act more cause esse part)
    (full : GodNamesTheFullyDescribedPrinciple act more cause esse part name) :
    GodExists name := by
  obtain ⟨s,top,all,every,remote,unique⟩ := desc
  exact ⟨s,full s top all every remote unique⟩

theorem irrefutable {W B T R : Type} (m : Profile W B) (w : W)
    (G : GradesFrame W B T R) (part : B → B → Prop) (name : B → Prop)
    (pop : InhabitedConcreteAt m.ontic m.concrete w) (weak : WholeRosterNotTrapped m w)
    (stable : StableIdentity B)
    (genus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (act : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (dep : DependentComponents G part)
    (full : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name) :
    NoDenial name := by
  intro denial
  apply (wholeRosterIsInhabitedRootNotAbsent m w).mp weak pop
  intro root
  have desc := description m w G part root stable genus act ground grades being transfer dep
  exact denial (named _ _ _ _ _ _ desc full)

theorem positive {B : Type} (name : B → Prop) (h : GodExists name) : NoDenial name := by
  exact fun hno => hno h

theorem identityBoundary : IdentityBoundary := by
  intro B
  constructor
  · intro uniform x y cannotDiffer
    let m : Profile Unit B :=
      ⟨⟨⟨fun _ _ => True⟩, fun _ z => z = y, fun _ _ _ => False⟩,
        fun _ => True, fun _ _ _ => False⟩
    let G : GradesFrame Unit B Unit Unit := TruthCore.Causality.CartesianAdequacy.gradesOf
      (fun z _ => ¬¬ (z = y)) (fun _ _ _ => False) (fun _ _ _ => False) ()
    have root : ActualRoot m () y := ⟨⟨trivial,rfl⟩, fun _ h => h.2.2⟩
    have bg : Background m G (fun _ _ => False) := by
      refine ⟨?_, fun _ eq ne => ne eq, fun _ _ _ _ h => False.elim h,
        fun ⟨_,_,h⟩ => False.elim h, fun _ _ h => h, fun _ _ _ _ _ h _ => h,
        fun _ _ h => False.elim h⟩
      intro _ a ha b ne hb
      exact hb fun e => ha.1 fun f => ne (e.trans f.symm)
    obtain ⟨s,_,_,_,_,unique⟩ := uniform m G _ ⟨y,root⟩ bg
    exact (unique x ⟨cannotDiffer, fun _ h => h⟩).trans
      (unique y ⟨fun ne => ne rfl, fun _ h => h⟩).symm
  · intro stable m G part root bg
    obtain ⟨genus,act,ground,grades,being,transfer,dep⟩ := bg
    exact description m () G part root stable (genus _) act ground grades being transfer dep

private theorem stableBool : StableIdentity Bool := by
  intro x y nn
  cases x <;> cases y
  · rfl
  · exact (nn fun e => Bool.noConfusion e).elim
  · exact (nn fun e => Bool.noConfusion e).elim
  · rfl

private theorem fixedEdges (P : Prop) (x y : Bool) :
    (scene P).grounds () y x ∨ ¬ (scene P).grounds () y x := by
  change (y = false ∧ x = true) ∨ ¬ (y = false ∧ x = true)
  cases x <;> cases y
  · exact .inr fun h => Bool.noConfusion h.2
  · exact .inr fun h => Bool.noConfusion h.1
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr fun h => Bool.noConfusion h.1

theorem casesAtTwo : Test.Cases := by
  intro P
  have pop : InhabitedConcreteAt (scene P).ontic (scene P).concrete () :=
    ⟨true,trivial,.inl rfl⟩
  have present : (scene P).ontic.ExistsAt () false → P :=
    fun h => Or.elim h (fun e => Bool.noConfusion e) id
  have iffRoot : ActualRootExistsAt (scene P) () ↔ P ∨ ¬ P := by
    constructor
    · rintro ⟨(_|_),h⟩
      · exact .inl (present h.1.2)
      · exact .inr fun hp => h.2 false ⟨trivial,.inr hp,rfl,rfl⟩
    · rintro (hp|no)
      · exact ⟨false, ⟨trivial,.inr hp⟩, fun _ h => Bool.noConfusion h.2.2.2⟩
      · refine ⟨true, ⟨trivial,.inl rfl⟩, fun y h => ?_⟩
        have eq : y = false := h.2.2.1
        exact no (present (eq ▸ h.2.1))
  have weak : WholeRosterNotTrapped (scene P) () :=
    (wholeRosterIsInhabitedRootNotAbsent _ _).mpr fun _ no =>
      TruthCore.Results.Logic.ExcludedMiddleIrrefutable.excludedMiddleIrrefutable P
        (fun h => no (iffRoot.mpr h))
  have bg : Background (scene P) (table P) nonePart := by
    refine ⟨?_, fun _ h => h, ?_, ?_, fun _ _ h => h, fun _ _ _ _ _ h _ => h,
      fun _ _ h => False.elim h⟩
    · rintro _ (_|_) top (_|_) ne here
      · exact (ne rfl).elim
      · exact ⟨rfl,rfl,present top.1⟩
      · exact (top.2 false ⟨rfl,rfl,present here⟩).elim
      · exact (ne rfl).elim
    · exact fun _ _ _ _ h => ⟨trivial,.inr h.2.2,h.1,h.2.1⟩
    · exact fun ⟨_,_,h⟩ => ⟨false,.inr h.2.2,fun _ bad => Bool.noConfusion bad.2.1⟩
  have full : GodNamesTheFullyDescribedPrinciple (table P).InAct (table P).MoreIn
      (table P).CausesIn (table P).esse nonePart (described P) :=
    fun _ top all every remote unique => ⟨top,all,every,remote,unique⟩
  obtain ⟨genus,act,ground,grades,being,transfer,dep⟩ := bg
  have irr := irrefutable (scene P) () (table P) nonePart (described P) pop weak stableBool
    (genus _) act ground grades being transfer dep full
  refine ⟨pop,weak,⟨genus,act,ground,grades,being,transfer,dep⟩,full,irr,?_,iffRoot,?_⟩
  · refine ⟨fun check => iffRoot.mp (checkedRoot _ _ pop weak check), ?_⟩
    rintro (hp|no)
    · refine ⟨[true,false], ?_, fun x _ y _ => fixedEdges P x y⟩
      exact fun x => ⟨fun _ => ⟨trivial,.inr hp⟩, fun _ => by
        cases x
        · exact .tail _ (.head _)
        · exact .head _⟩
    · refine ⟨[true], ?_, fun x _ y _ => fixedEdges P x y⟩
      intro x
      constructor
      · intro hx
        cases hx with
        | head => exact ⟨trivial,.inl rfl⟩
        | tail _ h => exact nomatch h
      · intro h
        have eq : x = true := Or.resolve_right h.2 no
        exact eq.symm ▸ List.Mem.head _
  · constructor
    · rintro ⟨(_|_),h⟩
      · exact .inl (present h.1.1)
      · exact .inr fun hp => h.1.2 false ⟨rfl,rfl,hp⟩
    · intro answer
      have desc := description _ () (table P) nonePart (iffRoot.mpr answer) stableBool
        (genus _) act ground grades being transfer dep
      exact named _ _ _ _ _ _ desc full

theorem rosterBoundary : RosterBoundary := by
  constructor
  · intro uniform P
    obtain ⟨pop,weak,bg,full,_,_,_,answer⟩ := casesAtTwo P
    exact answer.mp (uniform _ _ _ _ pop weak bg full)
  · intro em m G part name pop weak bg full
    obtain ⟨genus,act,ground,grades,being,transfer,dep⟩ := bg
    exact ComponentDependence.godExists m () G part name pop weak em genus act ground
      grades being transfer dep full

end TruthCore.Results.Causality.RootJudgment
