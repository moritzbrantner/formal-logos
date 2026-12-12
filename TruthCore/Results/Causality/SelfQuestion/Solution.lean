module

public import TruthCore.Causality.SelfQuestion
public import TruthCore.Results.Causality.RootPerfectionIntellect.Solution
public import TruthCore.Results.Logic.CorrectionCriterion.Solution

@[expose] public section
namespace TruthCore.Results.Causality.SelfQuestion
open TruthCore.Causality.SelfQuestion
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Causality.ParticipatedEsseScale (GivingPreservesDeterminations)
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Causality.RootPerfectionIntellect
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootPurity (ActualRootsWithoutLimitingPrinciple)
open TruthCore.Causality.PureActRoot
  (ActualRootHasEveryPureDetermination ActualRootDeterminationsArePure)
open TruthCore.Causality.WholePowerPerfection (UnlimitedIsOwnBeing)
open TruthCore.Causality.WholePowerPerfection.WisdomSelfUnderstanding
  (WisdomSelfCapacity SelfCapacityExercisedOrPotent TrueSelfApprehensionGrounded
    IntrinsicSelfKnowledge)

theorem capacity {B D C : Type}
    (OwnBeing : B → Prop) (Has : B → D → Prop) (wisdom : D) (form : B → Bool → C)
    (About Correct : C → B → Prop) (CanApprehend : B → C → Prop)
    (hEM : ExcludedMiddle)
    (hPair : Alternatives form About Correct)
    (hAccess : Access OwnBeing Has wisdom form CanApprehend)
    (hReverse : Reversal OwnBeing form CanApprehend) :
    WisdomSelfCapacity OwnBeing Has wisdom About Correct CanApprehend := by
  intro x ho hw
  obtain ⟨b, hb⟩ := hAccess x ho hw
  rcases hEM (Correct (form x b) x) with h | h
  · exact ⟨form x b, (hPair x b).1, h, hb⟩
  · exact ⟨form x (!b), (hPair x (!b)).1, (hPair x b).2.mpr h, hReverse x ho b hb⟩

theorem roots {W B T P D C R : Type}
    (F : CausalityFrame W B T R)
    (m : Profile W B) (w : W) (Composite : B → Prop)
    (essenceOf esseOf : B → P) (OwnBeing : B → Prop) (Has : B → D → Prop)
    (Pure : D → Prop) (wisdom : D) (About Correct : C → B → Prop)
    (CanApprehend Apprehends CognitivelyGrounded : B → C → Prop)
    (InPotency : B → R → Prop) (understanding : R)
    (q : EfficiencyProfile B P R) (Participated : B → Prop) (Total : B → B → R → Prop)
    (hNoLimits : ActualRootsWithoutLimitingPrinciple m w Composite F.PriorSimply essenceOf
      esseOf)
    (hOwn : UnlimitedIsOwnBeing Composite F.PriorSimply essenceOf esseOf OwnBeing)
    (hRecipient : Recipient m w q Participated Total Has wisdom)
    (hPreserve : GivingPreservesDeterminations q Participated Total Pure Has)
    (hPureWisdom : WisdomIsPure Pure wisdom)
    (hSelfCapacity : WisdomSelfCapacity OwnBeing Has wisdom About Correct CanApprehend)
    (hExercise : SelfCapacityExercisedOrPotent OwnBeing About CanApprehend Apprehends
      InPotency understanding)
    (hGrounding : TrueSelfApprehensionGrounded OwnBeing About Correct Apprehends
      CognitivelyGrounded) :
    PureActRootsKnowThemselves m w About Correct Apprehends CognitivelyGrounded InPotency := by
  -- Restrict the earlier proof to the singleton inventory. Only the
  -- given determination must be found in actual recipients.
  refine RootPerfectionIntellect.pureActRootsKnowThemselvesFromPurity
    F m w Composite essenceOf esseOf OwnBeing Has (fun d => Pure d ∧ d = wisdom)
    wisdom About Correct CanApprehend Apprehends CognitivelyGrounded InPotency
    understanding hNoLimits hOwn ?_ ⟨hPureWisdom, rfl⟩ hSelfCapacity hExercise hGrounding
  rintro g hg _ ⟨hp, rfl⟩
  obtain ⟨x, _, _, hx, hpart, hgive, hall, hw⟩ := hRecipient g hg
  exact hPreserve g x hx hpart hgive hall _ hp hw

theorem cost : Cost := by
  intro B D C own has k form about correct can pair access reverse x ho hw truth
  obtain ⟨b, hb⟩ := access x ho hw
  exact ((pair x b).2.mp (truth _ (pair x (!b)).1 (reverse x ho b hb)))
    (truth _ (pair x b).1 hb)

open TruthCore.Causality.SelfQuestion.Control
open TruthCore.Causality.IntentionalExemplarExtension.Control (rootProfile frame)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)

theorem root : ActualRoot rootProfile true true :=
  ⟨⟨trivial, Or.inl rfl⟩, fun _ h => Bool.noConfusion h.2.2.2.2⟩

theorem unique (x : Bool) (hx : ActualRoot rootProfile true x) : x = true := by
  cases x
  · exact (hx.2 true ⟨trivial, Or.inl rfl, rfl, rfl, rfl⟩).elim
  · rfl

theorem recipientHas (S : Set Content) (a : Option Bool) : has S a false () :=
  ⟨(false, true), rfl, rfl, Or.inl rfl⟩

theorem sourceHas (S : Set Content) (a : Option Bool) :
    has S a true () ↔ (false, true) ∈ S ∨ ((true, false) ∈ S ∧ a = some false) := by
  constructor
  · rintro ⟨⟨x,b⟩, h, hc, he⟩
    change b = !x at hc
    subst b
    cases x
    · exact .inl h
    · exact .inr ⟨h, (he.resolve_left (by decide)).2⟩
  · rintro (h | ⟨h, ha⟩)
    · exact ⟨(false,true), h, rfl, .inl rfl⟩
    · exact ⟨(true,false), h, rfl, .inr ⟨rfl, ha⟩⟩

theorem tests : Control.Tests := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x b
    cases x <;> cases b <;> simp [form, about, correct]
  · intro x
    constructor
    · intro h
      cases x
      · exact ⟨true, trivial, Or.inl rfl, rfl, rfl, rfl⟩
      · exact Bool.noConfusion h
    · rintro ⟨z, _, _, _, _, rfl⟩
      rfl
  · intro S a
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      have := unique g hg
      subst g
      exact ⟨false, by decide, ⟨trivial, Or.inr rfl⟩, trivial, rfl, ⟨rfl,rfl⟩,
        ⟨rfl,rfl⟩, recipientHas S a⟩
    · rw [← sourceHas]
      constructor
      · exact fun h => h true false trivial rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ () trivial (recipientHas S a)
      · intro h g _ _ _ edge _ _ _ _
        exact edge.1.symm ▸ h
    · constructor
      · intro h
        obtain ⟨⟨x,b⟩, hx, hc, hget, _, _, he⟩ := h true root (fun _ hp => hp)
        change x = true at hx
        change b = false at hc
        subst x b
        exact ⟨hget, (he.resolve_left (by decide)).2⟩
      · rintro ⟨h, ha⟩ g hg _
        have := unique g hg
        subst g
        exact ⟨(true,false), rfl, rfl, h, h, rfl, .inr ⟨rfl, ha⟩⟩
  · intro classify
    have same := (TruthCore.Results.Logic.CorrectionCriterion.characterization.1
      _ _ _ _).mp classify
    have eq : (fun b => uptake Set.univ false (form false b)) =
        (fun b => uptake Set.univ true (form true b)) :=
      funext fun _ => propext ⟨fun _ => trivial, fun _ => rfl⟩
    exact Bool.noConfusion ((same false true eq).mp rfl)

end TruthCore.Results.Causality.SelfQuestion
