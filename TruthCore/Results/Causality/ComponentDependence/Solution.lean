module

public import TruthCore.Causality.ComponentDependence

@[expose] public section

namespace TruthCore.Results.Causality.ComponentDependence
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.WholeRosterFoundation
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootRoute
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Mereology.UniversalFusionBoundary
open TruthCore.Causality.SpineRivalsAttributes (FirstBeingIsAComponentReading)
open TruthCore.Causality.ComponentDependence
open TruthCore.Causality.ComponentFirstness
open TruthCore.Causality.ActPriorityAtFirst

theorem componentsAtBeing {W B T R : Type} (G : GradesFrame W B T R) (part : B → B → Prop)
    (pot : B → R → Prop) (participated composite : B → Prop)
    (split : ComponentIsPotentialOrParticipated part pot participated)
    (receive : TruthCore.Causality.Round2Grounding.ParticipatedEsseHasDistinctCause participated G.CausesIn G.esse)
    (mixed : ActAndPotencyMakeComposite G.InAct pot composite)
    (unite : CompositeHasAUnitingCauseReading composite G.CausesIn G.esse) :
    DependentComponents G part := by
  intro p x hp ha
  rcases split p x hp with ⟨r, hr⟩ | h
  · exact unite p (mixed p r G.esse ha hr)
  · exact receive p h

theorem exactScope {W B T R : Type} (G : GradesFrame W B T R) (part : B → B → Prop)
    (s : B) (act : G.InAct s G.esse)
    (uncaused : ¬ DistinctCause (fun c y => G.CausesIn c y G.esse) s)
    (all : CausesAllInGenus G.InAct G.CausesIn G.esse s) :
    DependentComponents G part ↔ RemoteFromAll part s := by
  constructor
  · exact fun h x hx => uncaused (h s x hx act)
  · intro h p x hp ha
    have ne : p ≠ s := fun e => h x (e ▸ hp)
    exact ⟨s, Ne.symm ne, all p ne ha⟩

theorem godExists {W B T R : Type} (m : Profile W B) (w : W) (G : GradesFrame W B T R)
    (part : B → B → Prop) (name : B → Prop)
    (pop : InhabitedConcreteAt m.ontic m.concrete w)
    (roster : WholeRosterNotTrapped m w) (em : ExcludedMiddle)
    (genus : MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn)
    (existing : ExistingInActAt m.ontic G.InAct G.esse w)
    (ground : EsseCauseIsActualConcreteGround m w G.CausesIn G.esse)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (being : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (transfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (dep : DependentComponents G part)
    (full : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name) :
    GodExists name := by
  obtain ⟨s, hs⟩ := TruthCore.Results.Causality.WholeRosterFoundation.actualRootExists
    m w pop roster em
  have unique := maximumEqualsRoot m w G.InAct G.MoreIn G.CausesIn G.esse s hs
    em genus existing ground
  obtain ⟨y, hy⟩ := TruthCore.Results.Causality.GradesAtBeingRoutes.maximumExistsOfExistingRootAtBeing
    m w G.InAct G.MoreIn G.esse s hs existing grades em
  have top : IsMaximumIn G.InAct G.MoreIn G.esse s := unique y hy ▸ hy
  have all := genus G.esse s top
  have no : ¬ DistinctCause (fun c y => G.CausesIn c y G.esse) s :=
    fun ⟨c, ne, hc⟩ => hs.2 c (ground c s ne hs.1 hc)
  refine ⟨s, full s top all ?_ ((exactScope G part s top.1 no all).mp dep) unique⟩
  exact fun x r ne h => transfer s all x r ne (all x ne (being x r h)) h

theorem cover {W B T R : Type} [PartialOrder B] (G : GradesFrame W B T R)
    (part : B → B → Prop) (s x u : B) (sx : x ≠ s) (su : s ≤ u) (xu : x ≤ u)
    (act : G.InAct s G.esse)
    (uncaused : ¬ DistinctCause (fun c y => G.CausesIn c y G.esse) s)
    (bridge : ∀ a b, a < b → part a b) :
    (s < u ∧ part s u ∧ ¬ DependentComponents G part) ∨
    (s = u ∧ Composite s ∧ ¬ CompositeHasAUnitingCauseReading Composite G.CausesIn G.esse ∧
      ∀ prior, IsFirstBeing prior s → ¬ CompositePosteriorToComponentsReading part prior) := by
  by_cases e : s = u
  · subst u
    have lt := lt_of_le_of_ne xu sx
    have comp : Composite s := ⟨x, lt⟩
    exact .inr ⟨rfl, comp, fun h => uncaused (h s comp),
      fun _ first posterior => sx (first x (posterior x s (bridge x s lt)))⟩
  · have lt := lt_of_le_of_ne su e
    have enters := bridge s u lt
    exact .inl ⟨lt, enters, fun h => uncaused (h s u enters act)⟩

open TruthCore.Causality.ComponentDependence.Control

theorem comparison : Control.Cases := by
  have background : ∀ s part name, (RemoteFromAll part s → name s) →
      Background s part name := by
    intro s part name hn
    have root : ActualRoot (profile s) () s :=
      ⟨⟨trivial, trivial⟩, fun _ h => h.2.2.2 rfl⟩
    have unique : ∀ r x, IsMaximumIn (grades s).InAct (grades s).MoreIn r x → x = s :=
      fun _ _ h => Classical.byContradiction fun ne => h.2 s ⟨rfl, ne⟩
    refine ⟨⟨s, trivial, trivial⟩,
      TruthCore.Results.Causality.RootSupplyInterface.wholeRosterOfActualRootExists
        (profile s) () ⟨s, root⟩, Classical.em, fun _ _ _ h => False.elim h, ?_,
      fun _ _ => trivial, fun _ _ _ _ h => ⟨trivial, trivial, h⟩,
      fun _ => ⟨s, trivial, fun _ h => h.2 rfl⟩, fun _ _ _ => trivial,
      fun _ _ _ _ _ h _ => h, ?_⟩
    · intro r c hc x ne _
      exact ⟨unique r c hc, fun e => ne (e.trans (unique r c hc).symm)⟩
    · intro c hc _ _ remote _
      have e := unique _ _ hc
      subst c
      exact hn remote
  let a := atom false
  have lt : a < whole := by
    refine ⟨fun _ _ => trivial, fun h => ?_⟩
    have bad : true ∈ a.val := h (by trivial)
    exact Bool.noConfusion bad
  have union : unionLaw a := by
    intro x h
    have ne : x ≠ a := by
      intro eq
      rw [eq] at h
      obtain ⟨p, hp, hn⟩ := h
      obtain ⟨b, hb⟩ := p.property
      have eb : b = false := hp hb
      exact hn (fun z hz => (show b = z from eb.trans (Eq.symm hz)) ▸ hb)
    exact ⟨a, Ne.symm ne, rfl, ne⟩
  have first : ∀ s p, IsFirstBeing (grades s).PriorSimply p :=
    fun _ _ _ h => False.elim h
  refine ⟨TruthCore.Results.Mereology.UniversalFusionBoundary.checks.2.2.1, lt,
    ⟨background a _ _ (fun h => h whole lt), union, ⟨a, whole, ne_of_lt lt, lt, first a a⟩,
      ?_, fun ⟨_, h⟩ => h⟩,
    ⟨background whole _ _ (fun _ => rfl), ?_, ?_, fun h => h a whole lt (first whole a),
      ?_, ⟨whole, rfl⟩⟩,
    ⟨background a _ _ (fun _ => rfl), union, fun _ _ h => False.elim h, ⟨a, rfl⟩⟩⟩
  · intro h
    obtain ⟨_, _, hc⟩ := h a whole lt trivial
    exact hc.2 rfl
  · intro h
    obtain ⟨_, _, hc⟩ := h whole ⟨a, lt⟩
    exact hc.2 rfl
  · intro p x hp _
    have ne : p ≠ whole := ne_of_lt (lt_of_lt_of_le hp (show x ≤ whole from fun _ _ => trivial))
    exact ⟨whole, Ne.symm ne, rfl, ne⟩
  · rintro ⟨_, ground, post⟩
    exact (ground a whole (ne_of_lt lt) (post a whole lt)).2.2.2 rfl

theorem repair : Control.Repair := by
  let a := atom false
  obtain ⟨_, lt, ⟨bg, union, _, _, noGod⟩, _⟩ := comparison
  have root : ActualRoot withParts () a := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    intro p h
    rcases h.2.2 with given | ⟨le, nle⟩
    · exact given.2 rfl
    · obtain ⟨b, hb⟩ := p.property
      have eb : b = false := le hb
      exact nle (fun z hz => (show b = z from eb.trans (Eq.symm hz)) ▸ hb)
  have first : IsFirstBeing supports a :=
    fun p h => (root.2 p ⟨trivial, trivial, h⟩).elim
  refine ⟨bg, root, ⟨a, trivial, trivial⟩,
    TruthCore.Results.Causality.RootSupplyInterface.wholeRosterOfActualRootExists
      withParts () ⟨a, root⟩, fun _ _ => trivial, fun _ _ _ h => ⟨trivial, trivial, h⟩,
    fun _ _ _ _ h => ⟨trivial, trivial, .inl h⟩, fun _ _ h => .inr h,
    ⟨a, whole, ne_of_lt lt, lt, first⟩, fun h => h a whole lt first,
    fun _ h => ⟨a, Ne.symm h, rfl, h⟩, fun _ _ _ _ h => False.elim h, union, ?_, noGod⟩
  intro split
  rcases split a whole lt with ⟨_, h⟩ | ne
  · exact h
  · exact ne rfl

end TruthCore.Results.Causality.ComponentDependence
