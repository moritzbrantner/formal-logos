module

public import TruthCore.Results.Causality.UniformPortion.Solution
public import TruthCore.Causality.EpisodeDecision
public import TruthCore.Results.Explanation.InquiryPresence.Solution

/-! Worked applications of the two material tests to the same inquiry.
The live assessments may have different domains. Each application keeps
the frame, whole, grades and component relation fixed within a case. -/

@[expose] public section

namespace TruthCore.Results.Causality.UniformPortion
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentFirstness
open TruthCore.Causality.ComponentDependence
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Mereology.UniversalFusionBoundary
open TruthCore.Ontology.Spatiotemporal (Frame PartOfSpacetime Located)
open TruthCore.Ontology.Naturalism
open TruthCore.Ontology.NaturalismContrasts
open TruthCore.Ontology.NaturalismConsequences
open TruthCore.Causality.UniformPortion
open TruthCore.Causality.ActPriorityThetaEight (ActInBeingAndPotencyMakeComposite)
open TruthCore.Causality.Round2Grounding (ParticipatedEsseHasDistinctCause)
open TruthCore.Causality.DirectEsseRootRoute
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.EpisodeDecision (NamingSuffices)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Case.Catholicism
open TruthCore.Causality.UniformPortion.Control

namespace Decisions

structure Study where
  B : Type
  m : Profile Unit B
  G : GradesFrame Unit B Unit Bool
  F : Frame B
  part : B → B → Prop
  composite : B → Prop
  bounds : B → Span
  pot : B → Bool → Prop
  received : B → Prop

namespace Study
variable (d : Study)

def partN1 := PartNaturalism d.m.ontic d.F ()
def locatedN1 := ExistenceNaturalism d.m.ontic (Located d.F) ()
def sufficient := NamingSuffices d.G d.part
def dependent := DependentComponents d.G d.part
def covered := Coverage d.part d.bounds d.pot d.received
def middle := ∃ x, d.part x d.F.whole ∧ d.bounds x = (1/2,3/2)

/-- The seven premises of 76b4eaf9 plus the remaining material and
grades assumptions for the two applications. Coverage is left out. -/
def background : Prop :=
  ActualRootExistsAt d.m () ∧
  ExistingInActAt d.m.ontic d.G.InAct d.G.esse () ∧
  EsseCauseIsActualConcreteGround d.m () d.G.CausesIn d.G.esse ∧
  CompositeHasAUnitingCauseReading d.composite d.G.CausesIn d.G.esse ∧
  ExistingProperPartsAreComponents d.m.ontic d.F d.part () ∧
  ExistingComponentsMakeWholeComposite d.m.ontic d.F d.part d.composite () ∧
  TwoExist d.m.ontic () ∧
  CommonMaterial d.part d.bounds ∧ PartMakesComposite d.part d.composite ∧
  ParticipatedEsseHasDistinctCause d.received d.G.CausesIn d.G.esse ∧
  ActInBeingAndPotencyMakeComposite d.G.InAct d.pot d.G.esse d.composite ∧
  MaximumInGenusCausesAllInGenusReading d.G.InAct d.G.MoreIn d.G.CausesIn ∧
  GradesToMaximumAtBeing d.G.InAct d.G.MoreIn d.G.esse ∧
  ActualityOnlyInsofarAsBeingReading d.G.InAct d.G.esse ∧
  UniversalCauseTransfersPerfections d.G.InAct d.G.CausesIn d.G.esse

theorem consequences (bg : d.background) (cover : d.covered) :
    d.dependent ∧ d.sufficient ∧ ¬ d.partN1 := by
  obtain ⟨root, act, ground, unite, proper, internal, two, material, make,
    take, mixed, genus, grades, being, transfer⟩ := bg
  have dep := dependence d.G d.part d.bounds d.pot d.received d.composite
    cover material make take mixed unite
  have candidate := witness d.m () d.G d.part d.composite root act ground unite dep
  refine ⟨dep, ?_, againstPart d.m.ontic d.F () d.part d.composite candidate proper internal two⟩
  have roster := TruthCore.Results.Causality.RootSupplyInterface.wholeRosterOfActualRootExists
    d.m () root
  obtain ⟨s, hs⟩ := root
  exact fun name full => TruthCore.Results.Causality.ComponentDependence.godExists
    d.m () d.G d.part name ⟨s,hs.1⟩ roster Classical.em genus act ground grades being transfer dep full

end Study

/-- For any nonempty family meeting the assumptions, a single fixed
alternative beats denial and suspension on each of these questions. -/
theorem coveredInquiry {S : Type} (d : S → Study) (live : Set S) (ne : live.Nonempty)
    (bg : ∀ s ∈ live, (d s).background) (cover : ∀ s ∈ live, (d s).covered) :
    AssentRequired live (fun s => (d s).dependent) ∧
    AssentRequired live (fun s => (d s).sufficient) ∧
    AssentRequired live (fun s => ¬ (d s).partN1) := by
  have yes := TruthCore.Results.Explanation.InquiryPresence.inquiry.1
  have c := fun s h => (d s).consequences (bg s h) (cover s h)
  exact ⟨(yes _ _ _ ne).mpr (fun s h => (c s h).1),
    (yes _ _ _ ne).mpr (fun s h => (c s h).2.1),
    (yes _ _ _ ne).mpr (fun s h => (c s h).2.2)⟩

noncomputable def intervals (u : Item) : Study :=
  ⟨Item, scene, supply, world u, sub, made, Subtype.val,
    fun _ _ => False, fun _ => False⟩

open TruthCore.Causality.ComponentDependence.Control (grades withParts)

noncomputable def units : Study :=
  ⟨Body, withParts, grades (atom false), space, (· < ·), Composite, site,
    fun _ _ => False, (· ≠ atom false)⟩

theorem samples :
    (∃ u, (intervals u).background ∧ (intervals u).middle ∧
      (intervals u).covered ∧ (intervals u).locatedN1) ∧
    (units.background ∧ ¬ units.middle ∧ ¬ units.covered ∧ units.locatedN1 ∧
      ¬ units.dependent ∧ ¬ units.sufficient ∧ units.partN1) := by
  constructor
  · obtain ⟨material, make, cover, _, unite, _, root, act, ground, _,
      u, _, c, _, _, hc, _, subc, proper, internal, two, _, loc⟩ := continuousCase
    have unique : ∀ r x, IsMaximumIn supply.InAct supply.MoreIn r x → x = outside :=
      fun _ _ h => Classical.byContradiction fun ne => h.2 outside ⟨rfl, ne⟩
    refine ⟨u, ⟨⟨outside,root⟩, act, ground, unite, proper, internal, two,
      material, make, fun _ h => False.elim h, fun _ _ _ h => False.elim h,
      ?_, fun _ => ⟨outside, trivial, fun _ h => h.2 rfl⟩,
      fun _ _ _ => trivial, fun _ _ _ _ _ h _ => h⟩, ⟨c,subc,hc⟩, cover, loc⟩
    intro r y hy x ne _
    exact ⟨unique r y hy, fun e => ne (e.trans (unique r y hy).symm)⟩
  · obtain ⟨repair, _, _, _, _, miss, material, make, no, part, loc,
      proper, internal, two, _⟩ := atomicCase
    obtain ⟨bg, root, _, _, act, _, ground, _, _, _, take, _, unite, _, empty⟩ := repair
    obtain ⟨_, _, _, _, genus, _, _, maximum, being, transfer, full⟩ := bg
    obtain ⟨_, lt, ⟨_, _, _, fail, _⟩, _⟩ :=
      TruthCore.Results.Causality.ComponentDependence.comparison
    refine ⟨⟨⟨atom false, root⟩, act, ground, unite, proper, internal, two, material, make,
      take, fun _ _ _ h => False.elim h, genus, maximum, being, transfer⟩,
      fun ⟨p, _, eq⟩ => miss p eq, ?_, loc, fail, fun h => empty (h _ full), part⟩
    intro h
    rcases h (atom false) whole lt with (⟨_, bad⟩ | ne) | uniform
    · exact bad
    · exact ne rfl
    · exact no uniform

/-- The extra observation means an actual middle component. Within
this pair it selects the interval case. This makes no inference from
one middle component to coverage over arbitrary domains. -/
theorem investigation :
    ∃ d : Bool → Study,
      (∀ s, (d s).background) ∧
      AssentRequired Set.univ (fun s => (d s).locatedN1) ∧
      (∀ a, Permitted Set.univ (fun s => (d s).dependent) a) ∧
      (∀ a, Permitted Set.univ (fun s => (d s).sufficient) a) ∧
      (∀ a, Permitted Set.univ (fun s => (d s).partN1) a) ∧
      let pos := {s | (d s).middle}
      let neg := {s | ¬ (d s).middle}
      pos.Nonempty ∧ neg.Nonempty ∧
      AssentRequired pos (fun s => (d s).dependent) ∧
      AssentRequired pos (fun s => (d s).sufficient) ∧
      AssentRequired pos (fun s => ¬ (d s).partN1) ∧
      AssentRequired neg (fun s => ¬ (d s).dependent) ∧
      AssentRequired neg (fun s => ¬ (d s).sufficient) ∧
      AssentRequired neg (fun s => (d s).partN1) := by
  obtain ⟨⟨u, bg, central, cov, located⟩,
    other, absent, _, sits, noDep, noName, all⟩ := samples
  let d : Bool → Study := fun s => if s then intervals u else units
  let pos := {s | (d s).middle}
  let neg := {s | ¬ (d s).middle}
  have live : pos.Nonempty := ⟨true, central⟩
  have rest : neg.Nonempty := ⟨false, absent⟩
  have base : ∀ s, (d s).background := by rintro (_|_) <;> assumption
  have yes : ∀ s ∈ pos, (d s).covered := by
    rintro (_|_) h
    · exact (absent h).elim
    · exact cov
  have back (p : Study → Prop) (h : p units) : AssentRequired neg (fun s => p (d s)) := by
    apply (TruthCore.Results.Explanation.InquiryPresence.inquiry.1 _ _ _ rest).mpr
    rintro (_|_) hs
    · exact h
    · exact (hs central).elim
  obtain ⟨must, mixed, _⟩ := TruthCore.Results.Explanation.InquiryPresence.inquiry
  obtain ⟨dep, name, fails⟩ := (intervals u).consequences bg cov
  obtain ⟨depYes, suffYes, reject⟩ := coveredInquiry d pos live (fun s _ => base s) yes
  refine ⟨d, base, (must Bool Set.univ (fun s => (d s).locatedN1) ⟨true,trivial⟩).mpr ?_,
    mixed _ _ _ ⟨true,trivial,dep⟩ ⟨false,trivial,noDep⟩,
    mixed _ _ _ ⟨true,trivial,name⟩ ⟨false,trivial,noName⟩,
    mixed _ _ _ ⟨false,trivial,all⟩ ⟨true,trivial,fails⟩, live, rest, depYes, suffYes, reject,
    back (fun v => ¬ v.dependent) noDep, back (fun v => ¬ v.sufficient) noName, back _ all⟩
  rintro (_|_) _ <;> assumption

end Decisions
end TruthCore.Results.Causality.UniformPortion
