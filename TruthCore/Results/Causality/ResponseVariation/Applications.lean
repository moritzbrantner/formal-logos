module

public import TruthCore.Results.Causality.ResponseVariation.Solution
public import TruthCore.Results.Explanation.InquiryPresence.Solution

/-! Worked applications of the registered comparisons to the parent
description argument and the two accuracy aims. -/
@[expose] public section
namespace TruthCore.Results.Causality.ResponseVariation
open TruthCore.Causality.ResponseVariation
open TruthCore.Causality.ResponseVariation.Control
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.EpisodeGround.Control
open TruthCore.Causality.EpisodeGround.Control.Item
open TruthCore.Causality.EpisodeDecision (NamingSuffices)
open TruthCore.Causality.BruteFoundationBoundary (EveryContingentGroundedAt)
open TruthCore.Causality.ContingentBeingNode
open TruthCore.Causality.NecessaryRootFork
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.NecessaryConcreteRouteBridge (SimplyPriorIsActualConcreteGround)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)

private theorem here (b : Bool) (x : Item) : ActualConcrete (roster b) true x :=
  ⟨Or.inl rfl, Or.inr ⟨rfl, fun _ => rfl⟩⟩

/-- In both interpretations the same argument applies to every eligible
name. The new proofs of population and transfer illustrate alternative
routes in the fixed-content case. The episode and the earlier transfer
assignment already suffice in both cases. -/
theorem parentInBoth (b : Bool) :
    let m := roster b
    let G := frame true true true
    InhabitedConcreteAt m.ontic m.concrete true ∧ WholeRosterNotTrapped m true ∧
    EveryContingentGroundedAt m true ∧ EffectGrounded m true G ∧
    SimplyPriorIsActualConcreteGround m true G.PriorSimply ∧
    Transfer G ∧ NamingSuffices G part := by
  let G := frame true true true
  obtain ⟨em, common, _, eff, _⟩ := EpisodeGround.tests
  obtain ⟨_, shared⟩ := common true
  obtain ⟨prior, genus, _, grades, being, parts, _, covered, _⟩ := shared true true
  obtain ⟨cases, hit, _, _, contingentHere, _⟩ := comparison
  have pop : InhabitedConcreteAt (roster b).ontic (roster b).concrete true := by
    cases b
    · exact ⟨episode, here false episode⟩
    · exact ContingentBeingNode.inhabits _ _ contingentHere
  have root : ActualRoot (roster b) true source := by
    refine ⟨here b _, ?_⟩
    rintro y ⟨_, _, _, ⟨_, h⟩ | ⟨_, _, h | h⟩⟩ <;> cases h
  have whole := RootSupplyInterface.wholeRosterOfActualRootExists (roster b) true ⟨_, root⟩
  have grounded : EffectGrounded (roster b) true G := by
    intro c x ne _ hc
    obtain ⟨y, _, _, edge⟩ := eff true true c x ne ⟨Or.inl rfl, Or.inl rfl⟩ hc
    exact ⟨y, (here b y).1, (here b y).2, edge⟩
  have dep : EveryContingentGroundedAt (roster b) true := by
    rintro x _ _ ⟨_, v, _, absent⟩
    have ne : x ≠ source := by
      rintro rfl
      exact absent (Or.inl (by decide))
    exact grounded source x (Ne.symm ne) (here b x) (Or.inl ⟨rfl, ne⟩)
  have order : SimplyPriorIsActualConcreteGround (roster b) true G.PriorSimply :=
    fun y x ne h => ⟨(here b y).1, (here b y).2, (prior y x ne h).2.2⟩
  -- For the looser episode the removal test fails for the stimulus.
  -- Use the independently checked actual assignment in that case.
  have transfer : Transfer G := by
    cases b
    · exact (EpisodeGround.tests.2.2.2.2.2.2.1 true).2.1
    · have attributed := credit _ _ _ em (cases true).1 (cases true).2.1 hit
      exact EpisodeGround.transfer _ _ em covered attributed
  exact ⟨pop, whole, dep, grounded, order, transfer, fun label names =>
    EpisodeGround.parent (roster b) true G part label pop whole dep em order genus
      (fun _ _ => Or.inl rfl) grounded grades being transfer parts names⟩

/-- Hold fixed the stimulus contribution and the reports, then range
over all proposed extra conditions, including redundant ones. -/
abbrev Assignment := Bool × (Item → Bool → Set Item)
def live : Set Assignment :=
  {s | WithBackground (frame true s.1 true) (trials true) s.2}

theorem investigation :
    AssentRequired live (fun s =>
      (frame true s.1 true).CausesIn source subject true ∨ source ∈ s.2 subject true) ∧
    (∀ a, Permitted live (fun s => Transfer (frame true s.1 true)) a) ∧
    (∀ a, Permitted live (fun s => NamingSuffices (frame true s.1 true) part) a) ∧
    AssentRequired Set.univ (fun b => RouteNotCollapsedAt (roster b).ontic true) ∧
    (∀ a, Permitted Set.univ (fun b => SomeActualContingentAt (roster b) true) a) ∧
    (∀ a, Permitted Set.univ (fun b => NoNecessaryActStrictlyYieldsAllAt (roster b) true) a) := by
  obtain ⟨yes, mixed, _⟩ := TruthCore.Results.Explanation.InquiryPresence.inquiry
  obtain ⟨cases, _, _, _, node, excludes, _, all, act, _, _, _, enabled, must,
    _, fails, _, holds⟩ := comparison
  have main : (true, fun _ _ => ∅) ∈ live := by
    intro x r hx nr
    obtain ⟨hit, dep⟩ := (cases true).1 x r hx nr
    exact ⟨hit, dep.mono (fun _ h => Or.inl h)⟩
  have other : (false, additions) ∈ live := enabled
  have empty := EpisodeGround.tests.2.2.2.2.2.2.2.2
  refine ⟨(yes _ _ _ ⟨_, main⟩).mpr ?_, mixed _ _ _ ⟨_, main, holds⟩ ⟨_, other, fails⟩,
    mixed _ _ _ ⟨_, main, (parentInBoth true).2.2.2.2.2.2⟩
      ⟨_, other, fun h => empty.2 (h _ empty.1)⟩,
    (yes Bool Set.univ (fun b => RouteNotCollapsedAt (roster b).ontic true) ⟨true, trivial⟩).mpr (fun b _ => (cases b).2.2.2.2),
    mixed Bool Set.univ (fun b => SomeActualContingentAt (roster b) true) ⟨true, trivial, node⟩ ⟨false, trivial, ?_⟩,
    mixed Bool Set.univ (fun b => NoNecessaryActStrictlyYieldsAllAt (roster b) true) ⟨true, trivial, excludes⟩ ⟨false, trivial, fun h => h act⟩⟩
  · rintro ⟨a, extra⟩ h
    cases a
    · exact Or.inr (must extra h)
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact fun h => ContingentBeingNode.notEveryNecessary _ _ h all

/-- A powered device registers one of two values. An absent value
differs from a registered negative. The first input supplies power
and the second carries the signal. -/
def reading (k : Item → Bool) : Option Bool :=
  if k source then some (k stimulus) else none

/-- Under this interpretation the two questions have different
answers. In the powered rows the signal distinguishes the values.
Across all rows it does not suffice for a positive registration. -/
theorem device :
    (∀ k, (trials false episode false k ↔ (reading k).isSome = true) ∧
      (trials true episode false k ↔ reading k = some true) ∧
      (trials true subject true k ↔ reading k = some true)) ∧
    (∀ k j, k source = true → j source = true →
      (reading k = reading j ↔ k stimulus = j stimulus)) ∧
    reading (keepPower true) = some true ∧ reading (keepPower false) = some false ∧
    ¬ DependsOn reading {stimulus} ∧
    ¬ DependsOn (fun k => reading k = some true) {stimulus} := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro k
    cases hp : k source <;> simp [trials, reading, hp]
  · intro k j hk hj
    simp [reading, hk, hj]
  · intro fixed
    have e : reading (keepPower true) =
        reading (fun x => if x = source then false else true) :=
      fixed (by rintro x (rfl : x = stimulus); rfl)
    change some true = (none : Option Bool) at e
    cases e
  · intro fixed
    have e : (reading (keepPower true) = some true) =
        (reading (fun x => if x = source then false else true) = some true) :=
      fixed (by rintro x (rfl : x = stimulus); rfl)
    have bad : (none : Option Bool) = some true := e.mp rfl
    cases bad

/-- The reports of the non-esse response coincide, so the obligation to
account for power survives both interpretations. This does not extend
the all-causes token loss test to the loose interpretation. -/
theorem sourceInBoth (b : Bool) :
    AssentRequired {s : Assignment | WithBackground (frame true s.1 true) (trials b) s.2}
      (fun s => (frame true s.1 true).CausesIn source subject true ∨
        source ∈ s.2 subject true) := by
  have eq : {s : Assignment | WithBackground (frame true s.1 true) (trials b) s.2} =
      live := by
    ext s
    constructor <;> intro cond x r hx nr <;> cases r
    · exact (nr rfl).elim
    · exact cond x true hx nr
    · exact (nr rfl).elim
    · exact cond x true hx nr
  rw [eq]
  exact investigation.1

/-- Restricting the comparison to explanations with no additional
variable conditions selects exactly the positive verdict on transfer
in this pair of cases. -/
theorem restriction (a : Bool) :
    ProducersFix (frame true a true) (trials true) ↔ Transfer (frame true a true) := by
  obtain ⟨cases, _, _, _, _, _, _, _, _, _, _, no, _, _, _, fail, _, yes⟩ := comparison
  cases a
  · exact iff_of_false no fail
  · exact iff_of_true (cases true).1 yes

end TruthCore.Results.Causality.ResponseVariation
