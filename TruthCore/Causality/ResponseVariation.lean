module

public import TruthCore.Causality.EpisodeDecision
public import TruthCore.Logic.BearerEvidence
public import TruthCore.Causality.ContingentBeingNode

/-! Analyst comparison for #143. Trials vary exercises, not existence
at other worlds. Only the modal comparison uses the accessibility relation.
The two tests use opposite directions of an occurrence correspondence. -/
@[expose] public section
namespace TruthCore.Causality.ResponseVariation
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.ContingentBeingNode
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Logic.BearerEvidence (Detected)
open TruthCore.Case.Catholicism (GodExists)

variable {W B V T R E : Type}

/-- Reports for this particular realization. A bit retains a bearer's
designated exercise while the other exercises can be varied separately.
All masks must have meaningful reports for this interpretation to apply. -/
abbrev Trials (B R : Type) := B → R → (B → Bool) → Prop

/-- At fixed background each actual non-esse response occurs in the
all-on trial. Agreement on the exercises of its causes fixes the result.
A required variable enabler outside that set can falsify this premise. -/
def ProducersFix (G : GradesFrame V B T R) (q : Trials B R) : Prop :=
  ∀ x r, G.InAct x r → r ≠ G.esse →
    q x r (fun _ => true) ∧ DependsOn (q x r) {c | G.CausesIn c x r}

/-- The determinate response needs this very token under every tested
change. The token can still be present without the response. -/
def RequiresToken (G : GradesFrame V B T R) (index : B → R → E) (q : Trials B R) : Prop :=
  ∀ c x r t, x ≠ c → G.InAct x r → r ≠ G.esse → Token G index c x r t →
    ∀ mask, q x r mask → q t G.esse mask

/-- For each distinct cause at issue, withholding just its exercise
removes this token. An overdetermined production need not pass. -/
def TokenLoss (G : GradesFrame V B T R) (index : B → R → E) (q : Trials B R) : Prop :=
  ∀ c x r t, x ≠ c → G.InAct x r → r ≠ G.esse → Token G index c x r t →
    G.CausesIn c t G.esse → Detected (fun _ => q t G.esse) c

/-- A distinct, possibly nonproductive, input can instead be included
in the conditions under which producers fix the outcome. -/
def WithBackground (G : GradesFrame V B T R) (q : Trials B R)
    (extra : B → R → Set B) : Prop :=
  ∀ x r, G.InAct x r → r ≠ G.esse →
    q x r (fun _ => true) ∧ DependsOn (q x r) {c | G.CausesIn c x r ∨ c ∈ extra x r}

/-- A real modal alternative for the same subject and the same question.
Changing the test mask alone does not provide this premise. -/
def Varies (m : Profile W B) (w : W) (x : B) (response : W → Prop) : Prop :=
  ActualConcrete m w x ∧ response w ∧
    ∃ v, m.ontic.frame.access w v ∧ m.ontic.ExistsAt v x ∧ ¬ response v

/-- If this very particular still exists, the selected response still
occurs. This excludes reidentification by bearer and interval alone. -/
def ContentFixed (m : Profile W B) (w : W) (t : B) (response : W → Prop) : Prop :=
  ∀ v, m.ontic.frame.access w v → m.ontic.ExistsAt v t → response v

namespace Control
open TruthCore.Causality.EpisodeGround.Control
open Item

/-- A determinate production needs power and stimulus. The looser
description of a powered episode can survive a change of stimulus. -/
def trials (specific : Bool) : Trials Item Bool := fun x r k =>
  if r then x = subject ∧ k source = true ∧ k stimulus = true
  else x ≠ episode ∨ (k source = true ∧ (specific = true → k stimulus = true))

def keepPower (d : Bool) (x : Item) := if x = stimulus then d else true

def responds (d : Bool) := trials true subject true (keepPower d)

/-- Explicit interpretation of two selected trials as possibilities.
All other individuals persist. Causal assignments at the actual world
are exactly those in EpisodeGround. -/
def roster (specific : Bool) : Profile Bool Item :=
  { scene true with ontic := { (scene true).ontic with
      ExistsAt := fun d x => trials specific x false (keepPower d) } }

def additions (x : Item) (r : Bool) : Set Item :=
  {c | x = subject ∧ r = true ∧ c = source}

def Cases : Prop :=
  let both := frame true true true
  let secondary := frame true false true
  let fixed := roster true
  let loose := roster false
  (∀ a, ProducersFix both (trials a) ∧ RequiresToken both effect (trials a) ∧
    Varies (roster a) true subject responds ∧ ActualConcrete (roster a) true episode ∧
    RouteNotCollapsedAt (roster a).ontic true) ∧
  TokenLoss both effect (trials true) ∧ ¬ TokenLoss both effect (trials false) ∧
  ContentFixed fixed true episode responds ∧ SomeActualContingentAt fixed true ∧
  NoNecessaryActStrictlyYieldsAllAt fixed true ∧
  ¬ ContentFixed loose true episode responds ∧ EveryActualConcreteNecessaryAt loose true ∧
  NecessaryActStrictlyYieldsAllAt loose true ∧
  RequiresToken secondary effect (trials true) ∧ TokenLoss secondary effect (trials true) ∧
  ¬ ProducersFix secondary (trials true) ∧ WithBackground secondary (trials true) additions ∧
  (∀ extra, WithBackground secondary (trials true) extra → source ∈ extra subject true) ∧
  ¬ GeneralCredit secondary effect ∧ ¬ Transfer secondary ∧
  GeneralCredit both effect ∧ Transfer both

end Control
end TruthCore.Causality.ResponseVariation
