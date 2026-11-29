module

public import TruthCore.Logic.MatchedRecommendation
public import TruthCore.Modal.RevisionUptake
public import TruthCore.Causality.ExerciseContribution
public import TruthCore.Causality.IntentionalExemplarExtension

/-! Analyst continuation of the source-intellect investigation. The source
supplies a recipient's organization and a selected inferential execution.
Production, the recipient's token operation, and genuine apprehension are
different questions. No definition of cognition is introduced here.

The recommendation rule, routing operation, productive paths and modal source
frame are reused. The new test joins their interfaces and distinguishes a
source-covered process from a process with only source-owned immediate inputs.
Neither predicate defines the metaphysical no-co-cause parameter `Total` in
`GivingPreservesDeterminations`. Its application remains open.

Contents and truth conditions below are mathematical interpretations. The
event records stipulate productive contributors and a constitutive enabler;
neither their classification nor their realization in a cognitive subject
follows from a truth table. Absence of this recipient-style operation at the
source excludes that operation only, not higher-mode understanding.
-/

@[expose] public section

namespace TruthCore.Causality.SuppliedInference

open TruthCore.Logic.MatchedRecommendation (recommend)
open TruthCore.Modal.RevisionUptake (revise)
open TruthCore.Causality.JointGroups (Exercise Groups)
open TruthCore.Causality.ExerciseContribution (Step Realized Credit)
open TruthCore.Causality.Frame (CausalityFrame)

/-- Acceptance flags differ from the externally supplied truth valuation. -/
structure Input where
  atom : Fin 3
  antecedent : Fin 3
  consequent : Fin 3
  atomicAccepted : Bool
  conditionalAccepted : Bool

def recommendation (i : Input) : Option (Fin 3) :=
  recommend i.atom i.antecedent i.consequent i.atomicAccepted i.conditionalAccepted

/-- One contribution slot, not the recipient's entire belief or warrant. -/
def slot (i : Input) (q : Fin 3) : Bool := decide (recommendation i = some q)

/-- With override off the recommendation port is used; with override on a
separate route computes the same natural answer from the original input.
Interventions on the port leave that bypass input fixed. -/
def routed (i : Input) (q : Fin 3) (override port : Bool) : Bool :=
  revise (slot i q) port true override

/-- Reuse truth preservation, then compare the whole natural response
function with interventions on its intermediate port. The last two cases
show a successful match and a mismatch; `none` is no recommendation, not
rejection. This certificate does not supply semantics to an actual machine. -/
def ProtocolCertificate : Prop :=
  (∀ (i : Input) (q : Fin 3) (truth : Fin 3 → Bool),
    slot i q = true → truth i.atom = true →
    (!truth i.antecedent || truth i.consequent) = true → truth q = true) ∧
  (∀ (i : Input) (q : Fin 3) (override : Bool),
    routed i q override (slot i q) = slot i q) ∧
  (∀ (i : Input) (q : Fin 3),
    routed i q false false ≠ routed i q false true ∧
    routed i q true false = routed i q true true) ∧
  (recommendation ⟨0, 0, 1, true, true⟩ = some 1 ∧
    recommendation ⟨2, 0, 1, true, true⟩ = none)

/-- Selected productive coverage, not a definition of adequate explanation or
efficient totality. Every occurring event belongs to g or belongs to an actual
recipient whose esse g causes AND has a productive path from an event of g.
The shared frame owns cause-of-esse; `Exercise` owns actual contributor paths.
Their joint application to the same bearers is an explicit condition here.
There is no promotion of a constitutive enabler into an efficient cause. -/
def SourceCovers {W B T R E G S : Type} (F : CausalityFrame W B T R)
    (w : W) (m : Exercise B E G S) (g : B) : Prop :=
  F.history.ontic.ExistsAt w g ∧ ∀ e, m.occurs m.actual e →
    m.bearer e = g ∨
      (F.history.ontic.ExistsAt w (m.bearer e) ∧
        F.CausesIn g (m.bearer e) F.esse ∧
        ∃ u, m.bearer u = g ∧ Relation.TransGen (Step m) u e)

/-- All immediate productive inputs to this event belong to the source.
This is stronger in a different direction than tracing an input's actual
exercise to the source: a derivative recipient can still be its bearer.
Only exercised admitted records are considered. Enablers are not counted. -/
def OnlySourceInputs {B E G S : Type} (m : Exercise B E G S) (g : B) (e : E) : Prop :=
  ∀ group, m.exercisedGroups.admitted group → m.groups.effect group = e →
    ∀ u ∈ m.groups.contributors group, m.bearer u = g

namespace Control

/-- These name events of the selected process, not faculties or substances. -/
inductive Event | supply | constitution | premises | comparison | conclusion
  deriving DecidableEq

open Event

/-- `false` is the recipient; `true` is the existing necessary-source bearer.
Only the supply occurrence belongs to the source. -/
def bearer : Event → Bool
  | supply => true
  | _ => false

/-- The comparison and resulting conclusion are the selected processing
respect. This is not the pure-perfection predicate or HAS_INTELLECT_1. -/
def respect : Event → Bool
  | comparison | conclusion => true
  | _ => false

/-- The source supplies both the constitution and the premises. The
constitution enables the comparison and conclusion. In the mediated row the
comparison is the conclusion's productive input; in the bypass row the
premises feed an independent route to the same natural answer. These role
ascriptions are the model's interpretation, not inferred from covariance. -/
def groups (bypass : Bool) : Groups Event Event where
  contributors := fun target input => match target with
    | supply => False
    | constitution | premises => input = supply
    | comparison => input = premises
    | conclusion => input = (if bypass then premises else comparison)
  enablers := fun target input =>
    (target = comparison ∨ target = conclusion) ∧ input = constitution
  effect := id
  admitted := fun target => target ≠ supply

/-- A selected powered execution with input 0, 0→1, both accepted. Every
event occurs when supplied and none without supply. The two rows have exactly
the same occurrence function and bearer map; their last productive step
differs. This is an actual-record surrogate, not a reduction of causation to
necessitation and not an assertion that the source apprehends these inputs. -/
def process (bypass : Bool) : Exercise Bool Event Event Bool where
  groups := groups bypass
  bearer := bearer
  occurs := fun powered _ => powered = true
  allowed := fun _ => True
  actual := true
  exercised := fun target => target ≠ supply

/-- The inherited frame is held fixed, including its distinct actual
recipient and necessary source. No new modal, esse-causal or simplicity
interpretation is introduced. Source coverage includes the recipient's
constitution itself. Productive credit for its processing is not possession
of that processing by the source. The final equivalence tests the actual
comparison-to-conclusion path, not genuine rational basing or apprehension. -/
def ConstitutionCertificate : Prop :=
  (∀ bypass : Bool,
    (process bypass).coherent ∧
    SourceCovers IntentionalExemplarExtension.Control.frame true (process bypass) true ∧
    ¬ OnlySourceInputs (process bypass) true conclusion ∧
    constitution ∈ (process bypass).groups.enablers conclusion ∧
    constitution ∉ (process bypass).groups.contributors conclusion ∧
    Realized (process bypass) respect false true ∧
    ¬ Realized (process bypass) respect true true ∧
    Credit (process bypass) respect true false true ∧
    (Relation.TransGen (Step (process bypass)) comparison conclusion ↔ bypass = false)) ∧
  (IntentionalExemplarExtension.RootToEsseCauseAt
      IntentionalExemplarExtension.Control.frame
      IntentionalExemplarExtension.Control.rootProfile true ∧
    NecessaryRootFork.ActualRoot IntentionalExemplarExtension.Control.rootProfile true true ∧
    TruthCore.German.Kant.CosmologicalInference.NecessaryAt
      IntentionalExemplarExtension.Control.rootProfile.ontic true true)

end Control
end TruthCore.Causality.SuppliedInference
