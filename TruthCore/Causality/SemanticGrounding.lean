module

public import TruthCore.Alternatives.Intentionality943
public import TruthCore.Causality.SourceIntellectControls
public import TruthCore.Causality.ImitabilityPlurality
public import TruthCore.Logic.CorrectionCriterion

/-! # Semantic determination without a simplicity premise

Analyst formulations, attribution deferred. This investigation grants the
source-nature A4 account of #2187 and does not use a constituency restriction.
It separates functional truth conditions, identity of content, realized modal
conditions, evaluative order, and the SAME bearer's actual apprehension.

`Consumer` retains its existing etiological meaning. Its conditional algebra
does not turn a necessary source into a historically selected consumer. An A4
essential-function application would need a separately warranted adapter.
The source controls instead reuse the existing source-owned specification and
actual recipient cognition. They do not add a fresh definition of cognition.

All carriers, sets and functions below are mathematical representations.
Neither a singleton interpretation set nor a symbol named `good` certifies a
metaphysically realized content or norm. In particular, a supplied fine-content
tag is not evidence that two real thoughts differ, and finite situations are
not automatically all objectively possible worlds.
-/

@[expose] public section

namespace TruthCore.Causality.SemanticGrounding

open TruthCore.Alternatives.Intentionality943 (Consumer Semantics ConsumerContent)
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion FiberInvariant)
open TruthCore.Causality.Frame (CausalityFrame)

variable {O R E S C : Type}

/-- The local content fiber of the EXISTING ConsumerContent interface. A
content is admitted when its truth conditions match one selected response/end
pair. No existence, uniqueness, apprehension or metaphysical realization is
assumed. SelectedFor and SuccessCondition retain their existing primitives. -/
def ContentCandidates (consumer : Consumer O R E S) (Holds : C → S → Prop)
    (token : O) : Set C :=
  {content | ∃ response goal, consumer.SelectedFor token response goal ∧
    ∀ situation, Holds content situation ↔
      consumer.SuccessCondition response goal situation}

/-- OPEN functional individuation: all selected response/end pairs for one
token have the same success conditions. Different functions can satisfy this;
unique response/end identity is stronger than needed. Multiple incompatible
functions can falsify it. It does not define truth or objective goodness. -/
def UniformFunctionProfile (consumer : Consumer O R E S) (token : O) : Prop :=
  ∀ r g r' g', consumer.SelectedFor token r g →
    consumer.SelectedFor token r' g' →
    ∀ s, consumer.SuccessCondition r g s ↔ consumer.SuccessCondition r' g' s

/-- OPEN content individuation by the selected situation space. Appropriate
when contents ARE truth sets; not a default identity rule for structured
propositions, modes of presentation or objects apprehended as such. -/
def ContentExtensional (Holds : C → S → Prop) : Prop :=
  ∀ c d, (∀ s, Holds c s ↔ Holds d s) → c = d

/-- Uniform function profiles determine truth conditions. The additional
sufficient extensionality condition gives full content identity; neither
conclusion asserts an admitted content exists. The last clause connects the
local fiber to the existing consumer-content interface without changing its
interpretation. -/
def FunctionalDeterminacyLaws : Prop :=
  (∀ (O R E S C : Type) (consumer : Consumer O R E S)
      (Holds : C → S → Prop) (token : O),
    UniformFunctionProfile consumer token →
    ∀ c ∈ ContentCandidates consumer Holds token,
      ∀ d ∈ ContentCandidates consumer Holds token,
        ∀ s, Holds c s ↔ Holds d s) ∧
  (∀ (O R E S C : Type) (consumer : Consumer O R E S)
      (Holds : C → S → Prop) (token : O),
    UniformFunctionProfile consumer token → ContentExtensional Holds →
      (ContentCandidates consumer Holds token).Subsingleton) ∧
  (∀ (O K R E S C : Type)
      (f : TruthCore.Alternatives.MindPhysicalism.Frame O K)
      (s : Semantics O C S) (consumer : Consumer O R E S),
    ConsumerContent f s consumer ↔
      ∀ token, f.Mental token → s.content token ∈ ContentCandidates consumer s.Holds token)

/-- A selected inventory of constraints on possible content assignments.
Intrinsic constraints belong to the bearer; relational ones concern
mind-independent relations beyond it; interpretive ones depend on an
interpreter. These are candidate-set descriptions, NOT already certified
metaphysical grounds. No exhaustiveness or disjointness of actual grounds is
assumed. The distinction blocks equating all external grounding with thought. -/
structure GroundProfile (Content : Type) where
  intrinsic : Set Content
  relational : Set Content
  interpretive : Set Content

def GroundProfile.withRelations (p : GroundProfile C) : Set C :=
  p.intrinsic ∩ p.relational

def GroundProfile.complete (p : GroundProfile C) : Set C :=
  p.withRelations ∩ p.interpretive

/-- A conditional exhaustive DESCRIPTION of actual excluding grounds:
surviving candidates are precisely those ruled out by no actual ground in
the declared carrier. ActualGround and RulesOut are explicit primitives;
their metaphysical applicability and the carrier's coverage remain OPEN.
An unexplained cell is not brute actuality merely because the author omitted
a ground from the inventory. Primitive intrinsic facts can constrain a fiber. -/
def GroundCoverage {G : Type} (p : GroundProfile C)
    (ActualGround : G → Prop) (RulesOut : G → C → Prop) : Prop :=
  ∀ c, c ∈ p.complete ↔ ∀ g, ActualGround g → ¬ RulesOut g c

/-- Classification of the first layer making a fiber at most single-valued
(existence is separate and supplied by the controls),
plus an elementary set-algebra limit: external constraints admitting every
intrinsic candidate cannot repair intrinsic indeterminacy. The residual ground statement needs explicit
coverage. The four-way case split is bookkeeping, not a metaphysical proof or
a three-way exhaustive dilemma about all possible explanations. -/
def GroundingLaws : Prop :=
  (∀ (C : Type) (p : GroundProfile C),
    p.intrinsic.Subsingleton ∨
    (¬ p.intrinsic.Subsingleton ∧ p.withRelations.Subsingleton) ∨
    (¬ p.withRelations.Subsingleton ∧ p.complete.Subsingleton) ∨
    ¬ p.complete.Subsingleton) ∧
  (∀ (C : Type) (p : GroundProfile C),
    (∀ c ∈ p.intrinsic, c ∈ p.relational ∧ c ∈ p.interpretive) →
      (p.complete.Subsingleton ↔ p.intrinsic.Subsingleton)) ∧
  (∀ (C G : Type) (p : GroundProfile C) (ActualGround : G → Prop)
      (RulesOut : G → C → Prop) (actual : C),
    GroundCoverage p ActualGround RulesOut → actual ∈ p.complete →
    ¬ p.complete.Subsingleton →
      ∃ alternative, alternative ≠ actual ∧
        ∀ g, ActualGround g → ¬ RulesOut g alternative)

/-- OPEN realization map from the selected evaluation situations into the
same causal frame's accessible worlds. Every represented true content is
realized at its mapped world. `Realized` is a condition ON worlds, not a
syntactic truth set; interpreting this as real metaphysical modality remains
open even after the formal map is supplied. -/
def SoundRealization {W B T Q : Type} (F : CausalityFrame W B T Q) (w : W)
    (Holds : C → S → Prop) (Realized : C → W → Prop) (map : S → W) : Prop :=
  (∀ s, F.history.ontic.frame.access w (map s)) ∧
  (∀ c s, Holds c s → Realized c (map s))

/-- A separately OPEN coverage direction: each accessible realization is
represented at some situation. A sound map by itself supplies no coverage of
all objective possibilities, all intelligible objects, or all realizations. -/
def RealizationCoverage {W B T Q : Type} (F : CausalityFrame W B T Q) (w : W)
    (Holds : C → S → Prop) (Realized : C → W → Prop) : Prop :=
  ∀ c v, F.history.ontic.frame.access w v → Realized c v → ∃ s, Holds c s

/-- Transfer uses an actual witness and the explicit realization map. The
reverse direction is established under coverage. Mathematical satisfiability
alone is not metaphysical realization. No semantic or modal criterion implies
uptake. -/
def RealizationLaws : Prop :=
  ∀ (W B T Q S C : Type) (F : CausalityFrame W B T Q) (w : W)
      (Holds : C → S → Prop) (Realized : C → W → Prop) (map : S → W),
    SoundRealization F w Holds Realized map →
    (∀ c, (∃ s, Holds c s) →
      ∃ v, F.history.ontic.frame.access w v ∧ Realized c v) ∧
    (RealizationCoverage F w Holds Realized →
      ∀ c, (∃ s, Holds c s) ↔
        ∃ v, F.history.ontic.frame.access w v ∧ Realized c v)

/-- OPEN evaluative constitution: the supplied numerical weights realize
objective comparative goodness, not merely output frequency, function success
or an agent's interpretation. No argument here derives this interpretation.
The same obligation applies to a cognitive and a noncognitive source. -/
def ValueConstitution {X : Type} (value : X → Nat) (Good : X → X → Prop) : Prop :=
  ∀ x y, Good x y ↔ value y < value x

namespace Control

/-- One proper-function success profile, fixed before a content is assigned. -/
def consumer : Consumer Unit Unit Unit Bool where
  SelectedFor := fun _ _ _ => True
  SuccessCondition := fun _ _ s => s = false

def coarseHolds (content situation : Bool) : Prop := content = situation

/-- The second coordinate records a proposed finer content distinction that
the current truth evaluations do not inspect. Its REAL semantic significance
is not proved by the two tags' mathematical inequality. -/
abbrev Content := SourceIntellectControls.ContentSelection.Content

def holds (content : Content) (situation : Bool) : Prop := content.1 = situation

def refined (mode : Bool) : Set Content :=
  ContentCandidates consumer holds () ∩ {c | c.2 = mode}

/-- Both proper functions are present; each is nonconstant but their success
conditions disagree. This certifies the earlier prose-only multifunction
omission in intentionality-943.md without refuting stronger teleosemantics. -/
def multiple : Consumer Unit Bool Unit Bool where
  SelectedFor := fun _ _ _ => True
  SuccessCondition := fun response _ situation => response = situation

def intrinsicProfile (mode : Bool) : GroundProfile Content :=
  ⟨refined mode, Set.univ, Set.univ⟩

def relationalProfile (mode : Bool) : GroundProfile Content :=
  ⟨ContentCandidates consumer holds (), {c | c.2 = mode}, Set.univ⟩

def interpretedProfile (mode : Bool) : GroundProfile Content :=
  ⟨ContentCandidates consumer holds (), Set.univ, {c | c.2 = mode}⟩

def unresolvedProfile : GroundProfile Content :=
  ⟨ContentCandidates consumer holds (), Set.univ, Set.univ⟩

/-- Same proper functions, with unique extensional contents but distinct
coextensional finer contents; one explicit added selector repairs uniqueness.
The polyfunctional omission loses even truth-condition determinacy. All
candidate sets are inhabited, so no uniqueness comes from an empty fiber. -/
def ContentControls : Prop :=
  UniformFunctionProfile consumer () ∧
  ContentExtensional coarseHolds ∧
  (ContentCandidates consumer coarseHolds () = {false}) ∧
  (∀ tag, (false, tag) ∈ ContentCandidates consumer holds ()) ∧
  ¬ ContentExtensional holds ∧
  ¬ (ContentCandidates consumer holds ()).Subsingleton ∧
  (∀ mode, refined mode = {(false, mode)}) ∧
  (∀ bit, bit ∈ ContentCandidates multiple coarseHolds ()) ∧
  ¬ UniformFunctionProfile multiple () ∧
  ¬ (ContentCandidates multiple coarseHolds ()).Subsingleton

/-! The task controller formalizes the positive mechanism already proposed
in intentionality-943.md. A second world coordinate supplies the previously
requested finer-content test. This is an abstract controller, not a biological
history, a metaphysical necessity claim, or a cognitive subject. -/
def action (token approach : Bool) : Bool := if approach then token else !token

def succeeds (destination approach : Bool) (world : Bool × Bool) : Prop :=
  if approach then destination = world.1 else destination ≠ world.1

def taskData (token : Bool) (world : Bool × Bool) : Prop × Prop :=
  (succeeds (action token true) true world, succeeds (action token false) false world)

def coarseCorrect (token : Bool) (world : Bool × Bool) : Prop := token = world.1
def fineCorrect (token : Bool) (world : Bool × Bool) : Prop :=
  coarseCorrect token world ∧ world.2 = true

def TaskControls : Prop :=
  (∀ token world approach,
    succeeds (action token approach) approach world ↔ coarseCorrect token world) ∧
  (∀ token, AdmitsCriterion (taskData token) (coarseCorrect token)) ∧
  (∀ token, ¬ AdmitsCriterion (taskData token) (fineCorrect token)) ∧
  (∀ token, AdmitsCriterion (fun w => (taskData token w, w.2)) (fineCorrect token)) ∧
  (∀ token, ¬ AdmitsCriterion (fun _ : Bool × Bool => token) (coarseCorrect token))

/-- The new determinate content is compared with the existing recipient's
actual uptake. The consumer token is READ as the recipient's register (the
type links it to neither bearer), and the mode selector counts as
source-owned only through ContentSelection's `owned := True`; the agreement
of the refined fiber with recipient uptake is extensional, by construction.
The upstream selectedContentProfiles theorem already supplies the actual
root, genuine recipient cognition and their separate source-uptake slot.
The composition adds no new evidence for that old structural comparison. -/
def SourceControls : Prop :=
  ∀ mode noesis : Bool,
    let uptake := SourceIntellectControls.ContentSelection.apprehends
      mode false True True (noesis = true)
    let F := ImitabilityPlurality.Control.producingFrame
    let about := fun c : Content => IntentionalExemplarExtension.Control.about c.1
    let correct := fun c : Content => IntentionalExemplarExtension.Control.correct c.1
    ImitabilityPlurality.PositiveControl.SourceBasedAccount noesis
      ImitabilityPlurality.PositiveControl.values ∧
    (refined mode).Subsingleton ∧
    (∀ c, uptake false c ↔ c ∈ refined mode) ∧
    F.GivesAt true true false () ∧
    IntentionalExemplarExtension.ObjectiveEminence.ProducesActualKnower
      (fun g x => F.CausesIn g x F.esse) about correct uptake uptake true ∧
    IntentionalExemplarExtension.ObjectiveEminence.IntrinsicExemplarEminence
      TruthCore.Results.Causality.IntentionalExemplarExtension.ImmanentSelfPresence.Control.own
      TruthCore.Results.Causality.IntentionalExemplarExtension.ImmanentSelfPresence.Control.ownForm
      TruthCore.Results.Causality.IntentionalExemplarExtension.ObjectiveEminence.Control.hasOwnForm
      TruthCore.Results.Causality.IntentionalExemplarExtension.ImmanentSelfPresence.Control.primarySelf
      (SourceIntellectControls.ContentSelection.norms mode True)
      (fun g x => F.CausesIn g x F.esse) about correct uptake uptake true ∧
    (WholePowerPerfection.WisdomSelfUnderstanding.IntrinsicSelfKnowledge
      about correct uptake uptake true ↔ noesis = true) ∧
    (∀ c, uptake true c → noesis = true)

/-- Positive and negative realization assignments on the SAME inherited
necessary-source/contingent-effect frame. The negative content would assert
the source's nonexistence, so its constant mathematical truth table cannot
supply a sound map. Coverage is independently omitted by an empty truth
table while accessible realized effects remain. -/
def RealizationControls : Prop :=
  let F := ImitabilityPlurality.Control.producingFrame
  let H := fun (_ : Unit) (_ : Bool) => True
  let effect := fun (_ : Unit) w => F.history.ontic.ExistsAt w false
  let sourceAbsent := fun (_ : Unit) w => ¬ F.history.ontic.ExistsAt w true
  SoundRealization F true H effect (fun _ => true) ∧
  RealizationCoverage F true H effect ∧
  (∃ s, H () s) ∧
  (¬ ∃ v, F.history.ontic.frame.access true v ∧ sourceAbsent () v) ∧
  (∀ map : Bool → Bool, ¬ SoundRealization F true H sourceAbsent map) ∧
  SoundRealization F true (fun (_ : Unit) (_ : Bool) => False) effect (fun _ => true) ∧
  ¬ RealizationCoverage F true (fun (_ : Unit) (_ : Bool) => False) effect

/-- Same numerical source nature, same modal/causal/giving frame and the same
favouring capacities, but two independently assigned evaluative relations.
The constitution premise removes the reversed assignment. The primitive
values' interpretation as OBJECTIVE goodness remains an open application. -/
def NormativeControls : Prop :=
  let value := ImitabilityPlurality.PositiveControl.values
  let good := fun x y => value y < value x
  let reverse := fun x y => value x < value y
  let F := ImitabilityPlurality.PositiveControl.directedFrame value
  F.GivesAt true true false () ∧
  ValueConstitution value good ∧ ¬ ValueConstitution value reverse ∧
  good SelectionScope.Outcome.c SelectionScope.Outcome.d ∧
  ¬ reverse SelectionScope.Outcome.c SelectionScope.Outcome.d ∧
  (∀ G H, ValueConstitution value G → ValueConstitution value H →
    ∀ x y, G x y ↔ H x y)

/-- All four live constraint locations are inhabited. Relational and
interpreter selectors yield the same singleton while their specified loci
differ; they cannot be conflated on extensional output alone. -/
def LocusControls : Prop :=
  (∀ mode, (intrinsicProfile mode).intrinsic = {(false, mode)}) ∧
  (∀ mode, ¬ (relationalProfile mode).intrinsic.Subsingleton ∧
    (relationalProfile mode).withRelations = {(false, mode)}) ∧
  (∀ mode, ¬ (interpretedProfile mode).withRelations.Subsingleton ∧
    (interpretedProfile mode).complete = {(false, mode)}) ∧
  (∀ tag, (false, tag) ∈ unresolvedProfile.complete) ∧
  ¬ unresolvedProfile.complete.Subsingleton

end Control

/-- Constraint classification with inhabited controls for every locus. -/
def GroundingAndControls : Prop := GroundingLaws ∧ Control.LocusControls

/-- Both modal transfer directions and their separate omission controls. -/
def RealizationAndControls : Prop := RealizationLaws ∧ Control.RealizationControls

end TruthCore.Causality.SemanticGrounding
