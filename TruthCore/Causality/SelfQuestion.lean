module

public import TruthCore.Causality.RootPerfectionIntellect
public import TruthCore.Causality.ParticipatedEsseScale
public import TruthCore.Logic.CorrectionCriterion

/-! Analyst comparison of the question a thinker can consider and
which of its answers is correct. The two contents are about the
respective thinker. No first-person mode of presentation is inferred
from aboutness, and grasping a content need not be endorsing it. -/

@[expose] public section
namespace TruthCore.Causality.SelfQuestion
open BruteFoundationBoundary (Profile)
open NecessaryRootFork (ActualConcrete ActualRoot)
open EsseCauseEfficiency (EfficiencyProfile)
open RootPerfectionIntellect (PureActRootsKnowThemselves)
open ParticipatedEsseScale (GivingPreservesDeterminations)
open WholePowerPerfection.WisdomSelfUnderstanding
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

variable {W B P R D C : Type}

/-- The two sides of the question are about this subject and have
contradictory truth conditions at this subject. -/
def Alternatives (form : B → Bool → C) (About Correct : C → B → Prop) : Prop :=
  ∀ x b, About (form x b) x ∧ (Correct (form x (!b)) x ↔ ¬ Correct (form x b) x)

/-- A subsistent bearer of this determination can consider some side
of the question about itself. No sign and no correctness is specified. -/
def Access (OwnBeing : B → Prop) (Has : B → D → Prop) (wisdom : D)
    (form : B → Bool → C) (Can : B → C → Prop) : Prop :=
  ∀ x, OwnBeing x → Has x wisdom → ∃ b, Can x (form x b)

/-- Closure under considering the opposite, for this question alone. -/
def Reversal (OwnBeing : B → Prop) (form : B → Bool → C) (Can : B → C → Prop) : Prop :=
  ∀ x, OwnBeing x → ∀ b, Can x (form x b) → Can x (form x (!b))

/-- Each selected actual root is an efficient total giver of esse to
a distinct actual concrete participant with this determination. No
identification of efficient giving with actual grounding is assumed. -/
def Recipient (m : Profile W B) (w : W) (q : EfficiencyProfile B P R)
    (Participated : B → Prop) (Total : B → B → R → Prop) (Has : B → D → Prop)
    (wisdom : D) : Prop :=
  ∀ g, ActualRoot m w g → ∃ x, x ≠ g ∧ ActualConcrete m w x ∧
    q.InAct x q.esse ∧ Participated x ∧ q.EfficientlyCausesEsse g x ∧
    Total g x q.esse ∧ Has x wisdom

/-- At a bearer of the determination the two access rules imply that
the subject can grasp a false content. This tests the factive reading. -/
def Cost : Prop :=
  ∀ {B D C : Type} (own : B → Prop) (has : B → D → Prop) (k : D)
    (form : B → Bool → C) (about correct : C → B → Prop) (can : B → C → Prop),
    Alternatives form about correct → Access own has k form can → Reversal own form can →
    ∀ x, own x → has x k → ¬ (∀ c, about c x → can x c → correct c x)

namespace Control
open IntentionalExemplarExtension.Control (rootProfile frame)
open CogitoNecessaryConcrete (ActualConcreteGround)

abbrev Content := Bool × Bool
def form (x b : Bool) : Content := (x, b)
def about (c : Content) (x : Bool) := c.1 = x
def correct (c : Content) (x : Bool) := c.2 = !x

def own (x : Bool) := x = true
def participates (x : Bool) := x = false
def pure (_ : Unit) : Prop := True
def potency (_ : Bool) (_ : Unit) : Prop := False

def q : EfficiencyProfile Bool Bool Unit where
  InAct := fun _ _ => True
  CausesIn := frame.CausesIn
  esse := ()
  essenceOf := fun _ => true
  esseOf := id
  essentialPrinciplesAloneSufficeForEsse := fun _ => False
  EfficientlyCausesEsse g x := frame.CausesIn g x ()

/-- The effect entertains both signs concerning itself. The source's
range of actual apprehension S can concern either bearer or both.
In these models the capacity and its exercise coincide. -/
def uptake (S : Set Content) (x : Bool) (c : Content) : Prop :=
  if x then c ∈ S else c.1 = false

/-- Stipulated cognitive basis. Both subjects have evidence of a
ground for the recipient. The source can also have a complete answer
to its own question. Only a correct answer can serve here. -/
def basis (S : Set Content) (answer : Option Bool) (x : Bool) (c : Content) : Prop :=
  uptake S x c ∧ correct c c.1 ∧
    (c.1 = false ∨ (x = true ∧ answer = some c.2))

/-- Even one well-founded true apprehension suffices for the
determination in this model. Its object need not be the subject. -/
def has (S : Set Content) (answer : Option Bool) (x : Bool) (_ : Unit) : Prop :=
  ∃ c, basis S answer x c

def preserves (S : Set Content) (answer : Option Bool) : Prop :=
  GivingPreservesDeterminations q participates frame.CausesIn pure (has S answer)

def knows (S : Set Content) (answer : Option Bool) : Prop :=
  PureActRootsKnowThemselves rootProfile true about correct (uptake S) (basis S answer) potency

def Tests : Prop :=
  Alternatives form about correct ∧
  (∀ x, correct (form x true) x ↔ ∃ z, ActualConcreteGround rootProfile true z x) ∧
  (∀ S a, Recipient rootProfile true q participates frame.CausesIn (has S a) () ∧
    (preserves S a ↔ (false, true) ∈ S ∨ ((true, false) ∈ S ∧ a = some false)) ∧
    (knows S a ↔ (true, false) ∈ S ∧ a = some false)) ∧
  ¬ AdmitsCriterion (fun x b => uptake Set.univ x (form x b))
    (fun x => correct (form x true) x)

end Control
end TruthCore.Causality.SelfQuestion
