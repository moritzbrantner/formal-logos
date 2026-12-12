import TruthCore.Results.Causality.EpisodeGround.Solution
import TruthCore.Results.Causality.Round3CogitoBase.Solution
import TruthCore.Results.Causality.ComponentDependence.Solution

/-!
Reviewer exercises for the planning trial on 09c6d5f0.
Run with lake env lean Scratch/ResearchReview/StablePart.lean.
The first test concerns what an observed history can tell us in isolation.
The second brings back the source assumptions. Neither tests actual metaphysical unity.
-/
namespace ResearchReview.StablePart
open TruthCore.Causality
open TruthCore.Mereology.UniversalFusionBoundary
open TruthCore.Greek.Aristotle.Metaphysics
open TruthCore.Latin.Aquinas.SummaTheologiae

-- Two observations. All bodies have esse (false). The sum has the second
-- act precisely when the second atom does. The first atom is unchanged.
private def acts (t : Bool) (x : Body) (r : Bool) : Prop :=
  r = false ∨ (t = true ∧ true ∈ x.val)

private def capable (extra : Prop) (x : Body) (r : Bool) : Prop :=
  (∃ t, acts t x r) ∨ (extra ∧ x = atom false ∧ r = true)

private def potential (extra : Prop) (t : Bool) (x : Body) (r : Bool) : Prop :=
  capable extra x r ∧ ¬ acts t x r

-- Every observed act is within capacity. The changed assignment concerns
-- exactly one capacity that never has to be exercised in these observations.
example :
    atom false < whole ∧
    (∀ r, acts false (atom false) r ↔ acts true (atom false) r) ∧
    (∀ t, acts t whole true ↔ acts t (atom true) true) ∧
    ¬ acts false whole true ∧ acts true whole true ∧
    (∀ e t, PotencyIsUnactualizedCapacityReading (acts t) (potential e t) (capable e)) ∧
    (∀ t, potential True t (atom false) true) ∧
    (∀ t r, ¬ potential False t (atom false) r) := by
  have stable : ∀ t r, acts t (atom false) r ↔ r = false := by
    intro t r
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact Bool.noConfusion (show true = false from h)
    · exact Or.inl
  refine ⟨TruthCore.Results.Causality.ComponentDependence.comparison.2.1,
    fun r => (stable false r).trans (stable true r).symm, ?_, ?_,
    .inr ⟨rfl, trivial⟩, ?_, ?_, ?_⟩
  · intro t
    exact ⟨fun h => h.imp_right fun h => ⟨h.1, rfl⟩,
      fun h => h.imp_right fun h => ⟨h.1, trivial⟩⟩
  · rintro (h | ⟨h, _⟩) <;> contradiction
  · intro e t
    exact TruthCore.Results.Causality.Round3CogitoBase.potencyIsUnactualizedCapacityFromPrivation
      (acts t) (potential e t) (capable e) (fun x r => ¬ acts t x r)
      (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  · exact fun t => ⟨.inr ⟨trivial, rfl, rfl⟩, fun h => Bool.noConfusion ((stable t true).mp h)⟩
  · rintro t r ⟨(⟨u, h⟩ | ⟨h, _⟩), hn⟩
    · exact hn ((stable t r).mpr ((stable u r).mp h))
    · exact h

-- The stronger background used in componentsAtBeing excludes both
-- alternatives at the source directly, without observing change.
example {W B T R : Type} (G : Grades.GradesFrame W B T R) (s : B)
    (pot : B → R → Prop) (received composite : B → Prop)
    (actual : G.InAct s G.esse)
    (no : ¬ DistinctCause (fun c y => G.CausesIn c y G.esse) s)
    (give : Round2Grounding.ParticipatedEsseHasDistinctCause received G.CausesIn G.esse)
    (mixed : ActPriorityAtFirst.ActAndPotencyMakeComposite G.InAct pot composite)
    (unite : CompositeHasAUnitingCauseReading composite G.CausesIn G.esse) :
    (∀ r, ¬ pot s r) ∧ ¬ received s :=
  ⟨fun r h => no (unite s (mixed s r G.esse actual h)), fun h => no (give s h)⟩

open TruthCore.Causality.ComponentDependence.Control
open TruthCore.Causality.WholeRosterFoundation
open TruthCore.Causality.ExistenceActuality
open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing
open TruthCore.Logic.CogitoConcrete
open TruthCore.Case.Catholicism

-- Does restoring the additional input of fc46b7f9, or the changed
-- ground premise of b4b6c780, exclude the rival in df97b5c9?
-- Both conditionals are tested with the very same corrected priority.
private def Remainder {W : Type} (m : Profile W Body) (w : W) : Prop :=
    let G := { grades (atom false) with PriorSimply := supports }
    let part : Body → Body → Prop := (· < ·)
    let name : Body → Prop := fun _ => False
    InhabitedConcreteAt m.ontic m.concrete w ∧ WholeRosterNotTrapped m w ∧
    EveryContingentGroundedAt m w ∧ TruthCore.Logic.ExcludedMiddle ∧
    SimplyPriorIsActualConcreteGround m w G.PriorSimply ∧
    MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
    ExistingInActAt m.ontic G.InAct G.esse w ∧
    EsseCauseIsActualConcreteGround m w G.CausesIn G.esse ∧
    EpisodeGround.EffectGrounded m w G ∧
    GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
    ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
    UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse ∧
    ¬ NoComponentIsFirstBeingReading part G.PriorSimply ∧
    GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name ∧
    ¬ GodExists name

-- Every body exists at the only world. Contingent grounding is vacuous.
example : Remainder withParts () := by
  obtain ⟨bg, _, pop, roster, act, prior, ground, _, _, ban, _, _, _, _, none⟩ :=
    TruthCore.Results.Causality.ComponentDependence.repair
  obtain ⟨_, _, em, _, genus, _, _, approach, being, transfer, naming⟩ := bg
  refine ⟨pop, roster, ?_, em, prior, genus, act, ground, ?_, approach, being, transfer,
    ban, naming, none⟩
  · rintro _ _ _ ⟨_, _, _, h⟩
    exact (h trivial).elim
  · exact fun c x ne hx h => ⟨c, ground c x ne hx h⟩

-- Keep the actual scene. At the second world only the source exists.
-- The orders and grades in Remainder describe the actual world only.
private def alternate : Profile Bool Body where
  ontic := ⟨⟨fun _ _ => True⟩,
    fun w x => if w then True else x = atom false,
    fun w c x => w = true ∧ (withParts.ontic.Causes () c x)⟩
  concrete := withParts.concrete
  grounds := fun w c x => if w then supports c x else False

open TruthCore.German.Kant.CosmologicalInference
open TruthCore.Causality.NecessaryRootFork

example : Remainder alternate true ∧ ActualRoot alternate true (atom false) ∧
    NecessaryAt alternate.ontic true (atom false) ∧ ContingentAt alternate.ontic true whole := by
  obtain ⟨bg, root, _, _, act, prior, ground, _, _, ban, _, _, _, _, none⟩ :=
    TruthCore.Results.Causality.ComponentDependence.repair
  obtain ⟨_, _, em, _, genus, _, _, approach, being, transfer, naming⟩ := bg
  have necessary : NecessaryAt alternate.ontic true (atom false) := by
    intro w _
    cases w
    · exact rfl
    · trivial
  have here : ActualRoot alternate true (atom false) :=
    ⟨root.1, fun p h => root.2 p h⟩
  have roster := TruthCore.Results.Causality.RootSupplyInterface.wholeRosterOfActualRootExists
    alternate true ⟨atom false, here⟩
  have ne := ne_of_lt TruthCore.Results.Causality.ComponentDependence.comparison.2.1
  refine ⟨⟨?_, roster, ?_, em, ?_, genus, ?_, ?_, ?_, approach, being, transfer, ban,
    naming, none⟩, here, necessary, trivial, false, trivial, fun eq => ne (Eq.symm eq)⟩
  · exact ⟨atom false, trivial, trivial⟩
  · rintro x _ _ ⟨_, v, hv, absent⟩
    have other : x ≠ atom false := fun eq => absent (eq.symm ▸ necessary v hv)
    exact ⟨atom false, trivial, trivial, Or.inl ⟨rfl, other⟩⟩
  · exact fun y x h hp => prior y x h hp
  · exact fun x h => act x h
  · exact fun c x h hx hc => ground c x h hx hc
  · exact fun c x h hx hc => ⟨c, ground c x h hx hc⟩

end ResearchReview.StablePart
