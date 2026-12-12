module
public import TruthCore.Results.Causality.EpisodeGround.Solution
public import TruthCore.Results.Causality.EpisodeDecision.Solution

@[expose] public section
namespace TruthCore.Results.Causality.EpisodeGround
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.BruteFoundationBoundary (Profile EveryContingentGroundedAt)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing restrictGenus)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Causality.EpisodeGround.Control
open TruthCore.Causality.EpisodeGround.Control.Item
open TruthCore.Logic.FirstPersonWitness.Control (marked)
open TruthCore.Logic.AssertionRetorsion (OccurringThoughtIsRepresentedAsExisting)

/-- Keep the population and causal assignments. Include every supply
of being at the selected world among its grounds. -/
def enlarged : Profile Bool Item :=
  { scene true with grounds := fun v a b =>
      (scene true).grounds v a b ∨ (v = true ∧ supplies a b) }

/-- Joint instance of the original thirteen inputs with an episode.
The naming convention and the assignments are stipulations. -/
theorem original :
    let G := frame true true true
    let m := enlarged
    OccurringThoughtIsRepresentedAsExisting marked (m.ontic.ExistsAt true) (fun _ => episode) ∧
    InhabitedConcreteAt m.ontic m.concrete true ∧ WholeRosterNotTrapped m true ∧
    EveryContingentGroundedAt m true ∧ ExcludedMiddle ∧
    SimplyPriorIsActualConcreteGround m true G.PriorSimply ∧
    MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
    ExistingInActAt m.ontic G.InAct G.esse true ∧
    EsseCauseIsActualConcreteGround m true G.CausesIn G.esse ∧
    GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
    ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
    Transfer G ∧ NoComponentIsFirstBeingReading part G.PriorSimply ∧
    GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name ∧
    GodExists name := by
  let G := frame true true true
  obtain ⟨em, common, dep, _, _, _, facts, _⟩ := tests
  obtain ⟨⟨rep, pop, _, _, _⟩, shared⟩ := common true
  obtain ⟨prior, genus, actual, approach, being, parts, naming, _⟩ := shared true true
  have root : ActualRoot enlarged true source := by
    refine ⟨⟨Or.inl rfl, Or.inl rfl⟩, ?_⟩
    rintro y ⟨_, _, h | h⟩
    · rcases h with ⟨_, ⟨_, e⟩ | ⟨_, _, e | e⟩⟩ <;> cases e
    · rcases h with ⟨_, ⟨_, ne⟩ | ⟨_, e⟩⟩
      · exact ne rfl
      · cases e
  have whole := RootSupplyInterface.wholeRosterOfActualRootExists enlarged true ⟨source, root⟩
  have dependent : EveryContingentGroundedAt enlarged true := by
    intro x h hx hc
    obtain ⟨y, a, b, e⟩ := dep x h hx hc
    exact ⟨y, a, b, Or.inl e⟩
  have order : SimplyPriorIsActualConcreteGround enlarged true G.PriorSimply := by
    intro y x ne h
    obtain ⟨a, b, e⟩ := prior y x ne h
    exact ⟨a, b, Or.inl e⟩
  have direct : EsseCauseIsActualConcreteGround enlarged true G.CausesIn G.esse :=
    fun _ _ _ _ h => ⟨Or.inl rfl, Or.inl rfl, Or.inr ⟨rfl, h⟩⟩
  have transfer := (facts true).2.1
  exact ⟨rep, pop, whole, dependent, em, order, genus, actual, direct, approach,
    being, transfer, parts, naming,
    GradesAtBeingRoutes.directEsseRootGodExistsAtBeing enlarged true G.InAct G.MoreIn
      G.CausesIn G.esse G.PriorSimply part name pop whole dependent em order genus actual
      direct approach being transfer parts naming⟩

/-- Keep the same causal assignments but restrict grounding to local
bearing of the episode and grounding of the other participants.
All inputs to the weaker parent are present. Directness fails. -/
theorem localBearing :
    let G := frame true true true
    let m := scene true
    OccurringThoughtIsRepresentedAsExisting marked (m.ontic.ExistsAt true) (fun _ => episode) ∧
    InhabitedConcreteAt m.ontic m.concrete true ∧ WholeRosterNotTrapped m true ∧
    EveryContingentGroundedAt m true ∧ ExcludedMiddle ∧
    SimplyPriorIsActualConcreteGround m true G.PriorSimply ∧
    MaximumInGenusCausesAllInGenusReading G.InAct G.MoreIn G.CausesIn ∧
    ExistingInActAt m.ontic G.InAct G.esse true ∧
    EffectGrounded m true G ∧
    GradesToMaximumAtBeing G.InAct G.MoreIn G.esse ∧
    ActualityOnlyInsofarAsBeingReading G.InAct G.esse ∧
    Transfer G ∧ NoComponentIsFirstBeingReading part G.PriorSimply ∧
    GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse part name ∧
    ¬ EsseCauseIsActualConcreteGround m true G.CausesIn G.esse ∧ GodExists name := by
  let G := frame true true true
  obtain ⟨em, common, dep, grounded, _, _, facts, _⟩ := tests
  obtain ⟨⟨rep, pop, whole, _, _⟩, shared⟩ := common true
  obtain ⟨prior, genus, actual, approach, being, parts, naming, _, _, noPath, _⟩ :=
    shared true true
  have transfer := (facts true).2.1
  exact ⟨rep, pop, whole, dep, em, prior, genus, actual, grounded true true, approach,
    being, transfer, parts, naming, fun h => noPath (DirectRootSupply.path _ _ G h),
    parent (scene true) true G part name pop whole dep em prior genus actual
      (grounded true true) approach being transfer parts naming⟩

open TruthCore.Causality.EpisodeDecision
open TruthCore.Explanation.InquiryPresence (AssentRequired)

/-- In this family the case restriction selects precisely the transfer
cases. The narrower assent verdict on root protection uses only what
the two families already agree on. -/
theorem selection :
    (∀ s ∈ eitherSource, Transfer (grades s) ↔ s ∈ credited) ∧
    AssentRequired credited
      (fun s => NecessaryRootUncaused (scene s.1) true (grades s)) := by
  obtain ⟨_, common, _, _, _, _, facts, _⟩ := tests
  constructor
  · rintro ⟨f, a, b⟩ (h : a = true ∨ b = true)
    change Transfer (frame f a b) ↔ a = true
    cases a
    · have e := h.resolve_left (by decide)
      subst b
      exact iff_of_false (facts f).2.2.2.1 (by decide)
    · cases b
      · exact iff_of_true (facts f).2.2.1.1 rfl
      · exact iff_of_true (facts f).2.1 rfl
  · have nonempty : credited.Nonempty := ⟨(true, true, true), rfl⟩
    apply (TruthCore.Results.Explanation.InquiryPresence.inquiry.1 _ _ _ nonempty).mpr
    intro s _
    exact ((common s.1).2 s.2.1 s.2.2).2.2.2.2.2.2.2.2.1

end TruthCore.Results.Causality.EpisodeGround
