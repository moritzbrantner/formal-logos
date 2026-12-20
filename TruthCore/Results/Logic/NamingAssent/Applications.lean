module

public import TruthCore.Results.Logic.NamingAssent.Solution
public import TruthCore.Results.Causality.CapacityModes.FromGrounding
public import TruthCore.Results.Logic.ContrastiveWorldview.Solution

/-! Compare the two rules on the same bearer and test the extra demand
on a fixed designation in a model of formal and virtual possession. -/
@[expose] public section

namespace TruthCore.Results.Logic.NamingAssent
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootDescription
open TruthCore.Causality.TermSenseForks (NominalGod)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic.NamingAssent

/-- On a populated nominal description, the proposed interpretation
is exactly the old rule conditional on the richer description. -/
theorem conditional {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (GoodIn InPotency : B → R → Prop) (MoreIn : R → B → B → Prop)
    (PriorSimply ComponentOf : B → B → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill IsGod : B → Prop)
    (n : B) (hn : NominalGod p.InAct MoreIn p.CausesIn p.esse ComponentOf n) :
    Recognize m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
        Composite MatterForm Infinite Eternal HasIntellect HasWill IsGod ↔
      (UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
          Composite MatterForm Infinite Eternal HasIntellect HasWill →
        GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse ComponentOf IsGod) := by
  refine ⟨fun rule rich => naming _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rich rule, ?_⟩
  intro conditional x hx
  obtain ⟨top, all, each, remote, unique⟩ := hn
  have full := conditional ⟨x, hx, fun y hy => hx.1.2.2.1 y hy.1.1⟩
  exact (unique x hx.1.2.2.2.1).symm ▸ full n top all each remote unique

open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Logic (ExcludedMiddle)

/-- Substitute the naming derivation into the earlier identification.
All of the other inputs to that particular application remain explicit. -/
theorem viaRecognition {W Principle Respect : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being Principle Respect)
    (GoodIn InPotency : σ.Being → Respect → Prop) (MoreIn : Respect → σ.Being → σ.Being → Prop)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (hDesc : UniqueDescription m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill)
    (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (rule : Recognize m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod p.InAct MoreIn p.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect p.InAct)
      (IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill := by
  exact TruthCore.Results.Causality.RootDescription.identify σ m w p GoodIn InPotency MoreIn
    PriorSimply ComponentOf Composite MatterForm Infinite Eternal HasIntellect HasWill
    hDesc hEM hGenus hEsse (naming _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDesc rule) hGodMaximal hSuffice

open TruthCore.Causality.CapacityModes.Control (capacity)
open TruthCore.Results.Causality.CapacityModes.Example (named contrast)
open TruthCore.Causality.SpineRivalsAttributes (IntellectOnlyInMaterialCompositesReading)
open TruthCore.Results.Causality.SourceGrades.Example (derived parts)

/-- The earlier fixed designation and material restriction coexist.
Applying the necessary intellect condition to this name would be false. -/
theorem fixedName :
    IntellectOnlyInMaterialCompositesReading derived (capacity False) parts ∧
    GodExists (named False False).IsGod ∧
    ¬ GodHasIntellect (named False False).IsGod (capacity False) ∧
    GodHasIntellect (named True True).IsGod (capacity True) := by
  obtain ⟨_, _, material, _, existsName, _⟩ := contrast
  exact ⟨material, existsName, fun h => (h (0 : Nat) rfl).elim (fun ne => ne rfl) id,
    fun _ _ => Or.inr trivial⟩

open TruthCore.Logic.ThresholdBelief (skew)
open TruthCore.Logic.InvestigatorAssent (Verdict)
open TruthCore.Logic.InvestigatorAssent.Control (investigator)
open TruthCore.Logic.EpistemicAccuracy (error)
open TruthCore.Logic.NamingAssent.Control

/-- At the same evidence weights and actual point the ordinary verdict
at one price of withholding becomes inferior to withholding at another. -/
theorem trial :
    ∃ N : Bool → TransferRole → Prop, (∀ b, admissible (mind b) (mind b) (N b)) ∧
      Verdict skew (1/10) (investigator (1/10)) () () id false (events N)
        {b | GodExists (N b)} ∧
      ¬ GodExists (N false) ∧
      (∀ k : ℝ, 0 < k → k < 1/20 →
        let q := skew.real {b | GodExists (N b)}
        k < error q 1 ∧ k < error q 0) := by
  obtain ⟨prob, heavy, light, _⟩ := ThresholdBelief.skewSurvivor
  let := prob
  have pos (b : Bool) : 0 < skew.real {b} := by cases b <;> norm_num [heavy, light]
  obtain ⟨N, ok⟩ := test.2.2.2.2.1
  obtain ⟨_, _, _, ord, goal, std, _⟩ := InvestigatorAssent.tests
  obtain ⟨_, cheap, judge⟩ := answers test N ok skew pos
  refine ⟨N, ok, (judge _ _ _ _ _ _ _ (by norm_num : (0:ℝ) < 1/10)
    (by norm_num) std ord goal).1.mpr (by norm_num [heavy]), ?_, ?_⟩
  · intro h
    have mem : false ∈ {b | GodExists (N b)} := h
    rw [(test.2.2.2.2.2 N ok).2] at mem
    cases mem
  · intro k hk hk'
    apply cheap k hk
    rw [heavy, light]
    exact lt_min (by linarith) hk'

open TruthCore.Logic.ContrastiveWorldview (Comparison posteriorW)
open TruthCore.Logic.EpistemicAuthority
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.InvestigatorAssent (Standard ForBelief)
open MeasureTheory

/-- W is the intellectual-source account. Give a report any likelihood
depending on the first ten truth values and the intellect assignment
away from the source. Its posterior cannot convert a prior that misses
the threshold into assent. This restriction on the evidence is substantive. -/
theorem commonReport (N : Bool → TransferRole → Prop)
    (ok : ∀ b, admissible (mind b) (mind b) (N b))
    (report : (Fin 10 → Prop) → (TransferRole → Prop) → ℚ) (c : Comparison)
    (law : ∀ b : Bool, (if b then c.likelihoodW else c.likelihoodV) =
      report (fun i => b ∈ events N i.castSucc) (fun x => x ≠ .source ∧ mind b x))
    (μ : Measure Bool) [IsProbabilityMeasure μ] (weight : ∀ b, 0 < μ.real {b})
    (post : μ.real {true} = posteriorW c)
    (k : ℝ) (f : Frame) (a : f.Agent) (r : f.Consideration) (aims : f.Preference → Prop)
    (code : Set Bool → f.Content) (actual : Bool) (hk : 0 < k) (cap : k ≤ 1/2)
    (std : Standard μ k f a r aims code actual) (ord : OrdinaryDefinition f)
    (goal : GoalRelativeForce f aims) :
    posteriorW c = c.prior ∧
    (Verdict μ k f a r code actual (events N) {b | GodExists (N b)} ↔ 1 - k < c.prior) ∧
    (ForBelief f a r code {b | GodExists (N b)}ᶜ ↔ (c.prior : ℝ) < k) := by
  have inputs (b : Bool) : (fun i : Fin 10 => b ∈ events N i.castSucc) = fun _ => True := by
    funext i
    have ne : i.castSucc ≠ 10 := fun h => (Nat.ne_of_lt i.isLt) (congrArg Fin.val h)
    simp [(test.2.2.2.2.2 N ok).1, ne]
  have others (b : Bool) :
      (fun x => x ≠ TransferRole.source ∧ mind b x) = fun x => x = .producer := by
    funext x
    cases x <;> simp [mind]
  have same : c.likelihoodW = c.likelihoodV := by
    have first := law true
    have second := law false
    rw [inputs, others] at first second
    exact first.trans second.symm
  have unchanged := (ContrastiveWorldview.updateConstraints c).2.2.2.1 same
  have judge := (answers test N ok μ weight).2.2 k f a r aims code actual hk cap std ord goal
  rw [post, unchanged] at judge
  exact ⟨unchanged, judge⟩

end TruthCore.Results.Logic.NamingAssent
