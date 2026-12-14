module

public import TruthCore.Causality.SelfQuestion
public import TruthCore.Causality.RootPositiveIntellectWillControl

/-! Analyst comparison for #143. Attribution deferred. The content
`only x S` says that x has at least one efficient total giver of esse
and all such givers are in S. S is a restriction on candidates, not a
list of actual causes. Equality of restrictions indexes the same
content here. No first-person presentation or assent is inferred. -/

@[expose] public section
namespace TruthCore.Causality.GiverAccess
open EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Latin.Aquinas.SummaTheologiae (PureAct)

variable {B P R D C : Type}

def givers (q : EfficiencyProfile B P R) (Total : B → B → R → Prop) (x : B) : Set B :=
  {y | CartesianAdequacy.TotalCauseIn (SoleEsseGiver.efficientGrades q) Total y x q.esse}

/-- Open. The subject's actual grounded grasp of these contents is
faithful to both the existence and the universal restriction. -/
def Fidelity (q : EfficiencyProfile B P R) (Total : B → B → R → Prop)
    (only : B → Set B → C) (App Ground : B → C → Prop) : Prop :=
  ∀ a x S, App a (only x S) → Ground a (only x S) →
    (givers q Total x).Nonempty ∧ givers q Total x ⊆ S

/-- Open. Each wise pure-act giver of this kind has two grounded
restrictions jointly isolating at most one candidate. Neither need
do this alone. Their joint uptake is a separate premise. -/
def Access (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (Has : B → D → Prop) (wisdom : D)
    (InPotency : B → R → Prop) (only : B → Set B → C) (App Ground : B → C → Prop) : Prop :=
  ∀ g x, PureAct InPotency g → Has g wisdom → q.InAct x q.esse →
    Participated x → g ∈ givers q Total x →
    ∃ S T, (S ∩ T : Set B).Subsingleton ∧
      (App g (only x S) ∧ Ground g (only x S)) ∧
      (App g (only x T) ∧ Ground g (only x T))

/-- Open integration rule restricted to the same subject and recipient.
It requires actual uptake with a cognitive basis. -/
def Integration (only : B → Set B → C) (App Ground : B → C → Prop) : Prop :=
  ∀ a x S T, App a (only x S) ∧ Ground a (only x S) →
    App a (only x T) ∧ Ground a (only x T) →
    App a (only x (S ∩ T)) ∧ Ground a (only x (S ∩ T))

/-- Open descriptive reference rule. When only one candidate is
admitted and it gives, a true restriction is about and correct of
that giver. It need not be the thinker. -/
def Reference (q : EfficiencyProfile B P R) (Total : B → B → R → Prop)
    (only : B → Set B → C) (About Correct : C → B → Prop) : Prop :=
  ∀ x S g, g ∈ givers q Total x → givers q Total x ⊆ S → S.Subsingleton →
    About (only x S) g ∧ Correct (only x S) g

namespace Control
open TruthCore.Case.Catholicism (TransferRole)
open RootPositiveIntellectWillControl (model profile)
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)
open RootPerfectionIntellect (PureActRootsKnowThemselves WisdomIsPure)
open ParticipatedEsseScale (GivingPreservesDeterminations)

abbrev Role := TransferRole
abbrev Content := Role × Set Role
abbrev Range := Set Role → Prop

/-- Of the old causal edges only the source giving to the producer
is selected as an efficient total gift here. -/
def q : EfficiencyProfile Role Role Bool where
  toProfile := profile
  EfficientlyCausesEsse g x := profile.CausesIn g x profile.esse
def total (g x : Role) (r : Bool) := g = .source ∧ x = .producer ∧ r = false
def participates (x : Role) := x = .producer
def pure (_ : Unit) : Prop := True
def potency (_ : Role) (_ : Bool) : Prop := False

def claim (x : Role) (S : Set Role) : Content := (x,S)
def about (c : Content) (b : Role) := b = c.1 ∨ (b ∈ c.2 ∧ c.2.Subsingleton)
def correct (c : Content) (b : Role) := about c b ∧ c.1 = .producer ∧ .source ∈ c.2

/-- Every subject considers every permitted restriction for the producer.
The idealization grants a cognitive basis on the true ones. The observations
determine only the range, never the presence of cognition in reality. -/
def app (A : Range) (_ : Role) (c : Content) := c.1 = .producer ∧ A c.2
def basis (A : Range) (a : Role) (c : Content) := app A a c ∧ .source ∈ c.2
def has (A : Range) (a : Role) (_ : Unit) := ∃ c, basis A a c

def left (b : Role) := b = .source ∨ b = .supporter
def right (b : Role) := b = .source ∨ b = .recipient
def both (b : Role) := (left b, right b)
def coarse : Range := AdmitsCriterion left
def separate : Range := fun S => coarse S ∨ AdmitsCriterion right S
def joint : Range := AdmitsCriterion both

def common (A : Range) :=
  SelfQuestion.Recipient model false q participates total (has A) () ∧
  GivingPreservesDeterminations q participates total pure (has A) ∧
  WisdomIsPure pure () ∧ Fidelity q total claim (app A) (basis A) ∧
  Reference q total claim about correct ∧
  basis A .source (claim .producer left)

def access (A : Range) := Access q participates total (has A) () potency claim (app A) (basis A)
def joins (A : Range) := Integration claim (app A) (basis A)
def knows (A : Range) :=
  PureActRootsKnowThemselves model false about correct (app A) (basis A) potency

def Tests : Prop :=
  NecessaryRootFork.ActualRoot model false .source ∧
  (common coarse ∧ joins coarse ∧ ¬ access coarse ∧ ¬ knows coarse) ∧
  (common separate ∧ access separate ∧ ¬ joins separate ∧ ¬ knows separate) ∧
  (common joint ∧ access joint ∧ joins joint ∧ knows joint)

end Control
end TruthCore.Causality.GiverAccess
