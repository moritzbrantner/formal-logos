module

public import TruthCore.Results.Causality.GiverAccess.Solution
public import TruthCore.Results.Causality.IntentionalExemplarExtension.Solution

/-! Two boundaries of the application. Neither efficient total giving
alone nor apprehension of just the recipient implies these restrictions. -/

@[expose] public section
namespace TruthCore.Results.Causality.GiverAccess
open TruthCore.Causality.GiverAccess
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Causality.IntentionalExemplarExtension (AboutHasSingleReferent)
open TruthCore.Latin.Aquinas.SummaTheologiae (PureAct)

/-- Even before integration, the universal restrictions cannot
accommodate a second total efficient giver in the selected case. -/
theorem oneGiver {B P R D C : Type} (q : EfficiencyProfile B P R)
    (Participated : B → Prop) (Total : B → B → R → Prop) (Has : B → D → Prop)
    (wisdom : D) (InPotency : B → R → Prop) (only : B → Set B → C)
    (App Ground : B → C → Prop)
    (hAccess : Access q Participated Total Has wisdom InPotency only App Ground)
    (hFidelity : Fidelity q Total only App Ground)
    (g x : B) (hAct : PureAct InPotency g) (hw : Has g wisdom)
    (hx : q.InAct x q.esse) (hp : Participated x) (hg : g ∈ givers q Total x) :
    (givers q Total x).Subsingleton := by
  obtain ⟨S, T, hOne, hs, ht⟩ := hAccess g x hAct hw hx hp hg
  exact hOne.anti (Set.subset_inter
    (hFidelity g x S hs.1 hs.2).2 (hFidelity g x T ht.1 ht.2).2)

open TruthCore.Causality.GiverAccess.Control
open TruthCore.Causality.RootPositiveIntellectWillControl (model)
open TruthCore.Causality.RootPerfectionIntellect (PureActRootsKnowThemselves)

/-- Treat every restriction as a predication about the recipient alone. -/
def focused (c : Content) (b : Role) := b = c.1
def focusedTruth (c : Content) (b : Role) := focused c b ∧ correct c b

/-- Keeping even the paired observations, actual apprehension and basis,
a unique referent fixed to the producer blocks agent reference. -/
theorem recipientOnly :
    AboutHasSingleReferent focused ∧
    ¬ Reference q total claim focused focusedTruth ∧
    ¬ PureActRootsKnowThemselves model false focused focusedTruth (app joint)
      (basis joint) potency := by
  have single : AboutHasSingleReferent focused :=
    fun _ _ _ a b => Eq.trans a (Eq.symm b)
  refine ⟨single, ?_, ?_⟩
  · intro ref
    have hg : .source ∈ givers q total .producer :=
      ⟨⟨rfl, Or.inl ⟨rfl, by decide⟩⟩, rfl, rfl, rfl⟩
    have ha := (ref .producer {.source} .source hg
      (fun _ h => h.2.1) Set.subsingleton_singleton).1
    exact IntentionalExemplarExtension.otherBeingNeedsOtherContent focused single
      .source .producer (by decide) _ (claim .producer {.source}) ha rfl rfl
  · intro hk
    obtain ⟨c, ha, _, happ, _⟩ := hk .source tests.1 (fun _ hp => hp)
    exact IntentionalExemplarExtension.otherBeingNeedsOtherContent focused single
      .source .producer (by decide) c c ha (Eq.symm happ.1) rfl

end TruthCore.Results.Causality.GiverAccess
