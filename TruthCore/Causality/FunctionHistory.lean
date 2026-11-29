module

public import TruthCore.Teleonomy.Mechanisms
public import TruthCore.Metaethics.OrganizationalMaintenance
public import TruthCore.Alternatives.Intentionality943
public import TruthCore.Explanation.PSRStrength
public import TruthCore.Logic.RootDescent

/-!
# Selected functions: realized history and exact explanatory scope

Analyst formulations; attribution deferred. This connects two existing
mechanisms, rather than assigning `Consumer.SelectedFor` independently:
`OrganizationalMaintenance` computes challenged reserve and `Teleonomy.retained`
uses the resulting benefit in differential retention. A token is a generation
and a variant. Each reserve challenge keeps its own bearer fixed; the successor
generation is a different token. Variant identity is not bearer identity.

This deliberately narrow, deterministic reproductive history has no mutation,
immigration, drift or anticipation. The selected role is unaided maintenance
under five specified demands. The choice of challenge and the sufficiency of
this history for a real proper function remain applicability obligations. The
adapter supplies neither mental-kind membership nor `ConsumerContent`, truth,
apprehension, normative authority or source-level understanding.

The second interface uses the existing `Arena.explains`. It separates two
OPEN coverage claims: every eligible function has a successful-output ground;
every such grounding output has an eligible function as a productive antecedent.
Accessibility applies to their alternating composition, not to each relation
separately. The established `RootDescent` kernel does the logical work. The
new application identifies the coverage that bootstrap activity and an
essential-function base respectively escape. No cognition predicate occurs.
-/

@[expose] public section
namespace TruthCore.Causality.FunctionHistory

open TruthCore.Teleonomy (Selection retained)
open TruthCore.Metaethics.OrganizationalMaintenance (Input State step full)
open TruthCore.Mereology.ArrangementDynamics (run)
open TruthCore.Alternatives.Intentionality943 (Consumer)
open TruthCore.Explanation.PSRStrength (Arena)

/-- Remaining reserve after five unaided, unregulated demands. This fixes a
particular competence challenge independently of which variant is retained;
it does not define all biological benefit or all proper functioning. -/
def challengeReserve (i : Input) : Nat :=
  (run step full (List.replicate 5
    { i with drive := true, help := 0, regulator := false, shock := false })).reserve.val

/-- Data for the stipulated history. `initial` is prior presence, not prior
selection. Each current input specifies the actual capacity/environment of
that generation's token, and may therefore change after an earlier selection.
Inheritance is explicit. No selected-function or cognition field occurs. -/
structure History where
  initial : Bool → Bool
  heritable : Nat → Bool → Bool
  input : Nat → Bool → Input

/-- Positive reserve under the independently fixed challenge feeds the
existing filter. It is not a generic evaluative predicate. -/
def benefit (h : History) (n : Nat) (v : Bool) : Bool :=
  decide (0 < challengeReserve (h.input n v))

/-- Reuse the canonical filter at every successor generation. -/
def present (h : History) : Nat → Bool → Bool
  | 0 => h.initial
  | n + 1 => retained ⟨present h n, h.heritable n, benefit h n⟩

def selection (h : History) (n : Nat) : Selection :=
  ⟨present h n, h.heritable n, benefit h n⟩

/-- Counterfactual intervention on the selected variant's benefit input only.
This probes the declared filter, not a causal identification in biology. -/
def retentionProbe (h : History) (n : Nat) (v : Bool) (b : Bool) : Bool :=
  retained { selection h n with advantageous :=
    fun u => if u = v then b else benefit h n u } v

/-- Generation and inherited variant; different generations are different
tokens even when their current capacities are identical. -/
abbrev Token := Nat × Bool

/-- Computed parent/offspring link, with actual successful retention. This is
a lineage relation defined from the mechanism, not a new primitive causal
frame or an identification with strict giving of esse. -/
def RetentionLink (h : History) (parent child : Token) : Prop :=
  child.1 = parent.1 + 1 ∧ child.2 = parent.2 ∧
    retained (selection h parent.1) parent.2 = true

/-- The token's selected role is derived from the preceding retention episode.
Initial tokens have no history in this deliberately finite-origin model.
Current failure does not erase the prior successful retention. This is one
role per retained variant, not an exhaustive theory of proper functions. -/
def Selected (h : History) (t : Token) : Prop :=
  match t.1 with
  | 0 => False
  | n + 1 => retained (selection h n) t.2 = true

/-- A concrete interpretation of the existing etiological consumer interface.
The unit response is native maintenance and its end is positive reserve under
the fixed demand. The situation is an actual input configuration. This does
not assert that any token is a representation or has truth-evaluable content. -/
def consumer (h : History) : Consumer Token Unit Unit Input where
  SelectedFor := fun t _ _ => Selected h t
  SuccessCondition := fun _ _ i => 0 < challengeReserve i

def SomeSelected (h : History) : Prop := ∃ t, Selected h t

/-- Proposed universal backward transfer of this SAME historical profile
along the computed lineage. This is not the corpus's pure-perfection/esse
transfer: historical selection is not assumed pure, and reproduction is not
silently identified with total giving of participated esse. -/
def BackwardPreservation (h : History) : Prop :=
  ∀ parent child, RetentionLink h parent child → Selected h child → Selected h parent

/-- A concrete failure of unrestricted history-preservation: the child's
role has a successful retention ground, while its productive parent has not
yet acquired this historical profile. This does not deny the parent's powers,
other functions, finality, causal grounds, or possible intellectual direction. -/
def AcquisitionBoundary (h : History) : Prop :=
  ∃ parent child, RetentionLink h parent child ∧ Selected h child ∧ ¬ Selected h parent

/-- Both the nonempty acquisition boundary and failure of backward transfer.
No assertion about preservation of actual apprehension occurs here. -/
def AcquisitionConsequence (h : History) : Prop :=
  AcquisitionBoundary h ∧ ¬ BackwardPreservation h

/-- Exact audit within this finite-origin mechanism. Imposing unrestricted
backward preservation excludes every selected token; it is not a harmless
reformulation of having explained how selection happens. -/
def PreservationAudit (h : History) : Prop :=
  BackwardPreservation h ↔ ¬ SomeSelected h

/-- The actual retention law, its history/occurrence distinction, and the
benefit intervention. Each clause can fail if the specified filter or history
is changed; none is a condition on an unconstrained semantic label. -/
def RetentionLaws (h : History) : Prop :=
  (∀ t, Selected h t ↔ 0 < t.1 ∧ present h t.1 t.2 = true) ∧
  (∀ parent child, RetentionLink h parent child ↔
    child = (parent.1 + 1, parent.2) ∧ present h parent.1 parent.2 = true ∧
      h.heritable parent.1 parent.2 = true ∧
      0 < challengeReserve (h.input parent.1 parent.2)) ∧
  (∀ n v, (retentionProbe h n v true = true ∧ retentionProbe h n v false = false) ↔
    present h n v = true ∧ h.heritable n v = true)

section ExplanatoryCoverage
variable {W B F : Type}

/-- A predecessor function through a successful-output fact, all in the SAME
world and fact-explanation relation. Function and output eligibility have
fixed domains supplied by the application. No temporal, causal or normative
identification is supplied just by belonging to either domain. -/
def FunctionAncestry (A : Arena W B F) (w : W) (Output : F → Prop) (g f : F) : Prop :=
  ∃ e, Output e ∧ A.explains w g e ∧ A.explains w e f

/-- OPEN historical coverage of the specified eligible-function class.
Essential functions need not satisfy it. An explanation of a later function
attribution is not automatically an explanation of an earlier capacity. -/
def HistoricalCoverage (A : Arena W B F) (w : W)
    (Eligible Output : F → Prop) : Prop :=
  ∀ f, Eligible f → ∃ e, Output e ∧ A.explains w e f

/-- OPEN closure, restricted to outputs actually proposed as grounds of an
eligible function. Such an output has an eligible function as an explanatory
antecedent. Successful activity alone supplies no such function or edge. -/
def GroundingActivityCovered (A : Arena W B F) (w : W)
    (Eligible Output : F → Prop) : Prop :=
  ∀ f e, Eligible f → Output e → A.explains w e f →
    ∃ g, Eligible g ∧ A.explains w g e

/-- An eligible function that no fact in the supplied Output class explains
at the world. This is only the absence of an eligible explaining output in
the chosen scope: it contains no bearer, nature or essential-function
condition. An acquired function satisfies it when its actual grounding output
is left out of `Output` (or `Output` is empty). Reading such a function as
held by nature (an essential or intrinsic function) is an application bridge
that is not encoded here. `¬ HistoricalCoverage` holds exactly when some
eligible fact satisfies this condition. -/
def OutputUngroundedFunction (A : Arena W B F) (w : W) (Eligible Output : F → Prop)
    (f : F) : Prop :=
  Eligible f ∧ ¬ ∃ e, Output e ∧ A.explains w e f

/-- Only one eligible accessible function is needed. Global well-foundedness
of all explanation is stronger. Accessibility of the composed ancestry is
not inferred from separate well-foundedness of the two sorts of edge. -/
def AccessibleFunction (A : Arena W B F) (w : W)
    (Eligible Output : F → Prop) : Prop :=
  ∃ f, Eligible f ∧ Acc (FunctionAncestry A w Output) f

/-- The two coverage demands cannot both hold under the accessibility input.
This is a scope fork, not an exhaustive classification of metaphysical sources
or a claim that either surviving alternative is an adequate ultimate account. -/
def CoverageFork (A : Arena W B F) (w : W) (Eligible Output : F → Prop) : Prop :=
  ¬ HistoricalCoverage A w Eligible Output ∨
    ¬ GroundingActivityCovered A w Eligible Output

end ExplanatoryCoverage

namespace HistoryAdapter

inductive Phase | presence | function | output
  deriving DecidableEq

abbrev Fact := Token × Phase

/-- Fixed interpretation of the fact interface for this mechanism. The
function-to-output edge records the productive use of an already selected,
currently successful performer. The output-to-function edge records the
computed retention of its successor. Admitting these as explanations is a
stipulated local reading, not a deduction that selected history causes the
capacity. In particular, this is NOT an exhaustive explanation relation:
initial successful activity has an explicit input/recurrence but no selected
function as its antecedent. Bearers are generation tokens, not variants. -/
def arena (h : History) : Arena Unit Token Fact where
  ontic := {
    frame := ⟨fun _ _ => True⟩
    ExistsAt := fun _ t => present h t.1 t.2 = true
    Causes := fun _ p c => RetentionLink h p c }
  holds := fun _ f => match f.2 with
    | .presence => present h f.1.1 f.1.2 = true
    | .function => Selected h f.1
    | .output => present h f.1.1 f.1.2 = true ∧ benefit h f.1.1 f.1.2 = true
  exist := fun t => (t, .presence)
  explains := fun _ p q => match p.2, q.2 with
    | .function, .output => p.1 = q.1 ∧ Selected h p.1 ∧
        present h p.1.1 p.1.2 = true ∧ benefit h p.1.1 p.1.2 = true
    | .output, .function => RetentionLink h p.1 q.1
    | _, _ => False
  conjunct := fun _ _ => False

def eligible (h : History) (f : Fact) : Prop := f.2 = .function ∧ Selected h f.1
def output (h : History) (f : Fact) : Prop :=
  f.2 = .output ∧ present h f.1.1 f.1.2 = true ∧ benefit h f.1.1 f.1.2 = true

/-- Checked connection of the actual history to the scoped coverage test.
The time-rank bound is on the alternating ancestry, not a conflation of modal
worlds with generations. A history containing a selected token fails selected-function closure
although its historical coverage and accessibility both hold. -/
def Certificate (h : History) : Prop :=
  HistoricalCoverage (arena h) () (eligible h) (output h) ∧
  (∀ g f, FunctionAncestry (arena h) () (output h) g f → g.1.1 < f.1.1) ∧
  (SomeSelected h → AccessibleFunction (arena h) () (eligible h) (output h) ∧
    ¬ GroundingActivityCovered (arena h) () (eligible h) (output h))

end HistoryAdapter

end TruthCore.Causality.FunctionHistory
