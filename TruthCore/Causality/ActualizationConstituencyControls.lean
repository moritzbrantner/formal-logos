module

public import TruthCore.Causality.ActualizationConstituency

/-!
# Ordinary calibration and omission controls

Analyst formulations, attribution deferred. The pair of Boolean factors is
an ordinary mathematical dependence example, not an A4 or intellectual-world
model. Both factors are effective in the whole's AND/OR responses. The whole
state contains their complete pair; varying a factor changes that whole state.
`real` and actuality are supplied separately. No physical necessity, pure act,
cognitive correctness, or metaphysical possibility is certified by these tests.
-/

@[expose] public section

namespace TruthCore.Causality.ActualizationConstituency.Control

open TruthCore.Causality.ActualizationConstituency
open TruthCore.Causality.IntentionalUnity (RealizersCoverConstituents)
open TruthCore.Causality.IntentionalExemplarExtension.ObjectiveEminence
  (ConstitutivelySimple)

abbrev Factor := Fin 3
abbrev Probe := Bool × Bool

/-- 0 is the whole, 1 and 2 its two represented proper factors. -/
def real (_ : Bool) (_ : Factor) : Prop := True
def whole : Factor := 0
def wholeRealizer (_ : Bool) : Factor := whole

/-- The complete whole profile varies along with either proper factor. -/
def state (s : Probe) (a : Factor) : Probe :=
  if a = 0 then s else if a = 1 then (s.1, false) else (false, s.2)

/-- Whole support has both factors; a proper factor has itself as support. -/
def support (a : Factor) : Set Factor :=
  if a = 0 then {1, 2} else {a}

def response (s : Probe) (c : Bool) : Bool :=
  if c then s.1 && s.2 else s.1 || s.2

/-- Complete whole realization, effective proper factors and local responses
provide support coverage but neither equality-coverage nor support closure.
Every represented constituent is actual in the reused factive arena. This
does not express absence of potency or absence of reception. -/
def WholeFactorControl : Prop :=
  WholePresented real true whole Set.univ wholeRealizer ∧
  ProperSupports real true whole Set.univ wholeRealizer support ∧
  SupportLocal Set.univ wholeRealizer support state response ∧
  ConstituentsDetectable real true whole Set.univ state response ∧
  SupportsCoverConstituents real true whole Set.univ wholeRealizer support ∧
  ¬ RealizersClosedUnderSupport Set.univ wholeRealizer support ∧
  ¬ RealizersCoverConstituents real true Set.univ wholeRealizer ∧
  Function.Injective (fun s => state s whole) ∧
  AllConstituentsActualAt (TruthCore.Causality.IntentionalUnity.Control.arena Nat.lt)
    () real true (fun a => a.val) ∧
  ¬ ConstitutivelySimple real true

def decomposedRealizer (c : Factor) : Factor := c
def decomposedResponse (s : Probe) (c : Factor) : Bool :=
  if c = 0 then s.1 && s.2 else if c = 1 then s.1 else s.2

/-- A constituent-complete ordinary inventory is closed without singleton
supports and remains composite. Closure is not simplicity in isolation. -/
def DecomposedControl : Prop :=
  WholePresented real true whole Set.univ decomposedRealizer ∧
  ProperSupports real true whole Set.univ decomposedRealizer support ∧
  SupportLocal Set.univ decomposedRealizer support state decomposedResponse ∧
  ConstituentsDetectable real true whole Set.univ state decomposedResponse ∧
  SupportsCoverConstituents real true whole Set.univ decomposedRealizer support ∧
  RealizersClosedUnderSupport Set.univ decomposedRealizer support ∧
  RealizersCoverConstituents real true Set.univ decomposedRealizer ∧
  ¬ SingletonRealizerSupports Set.univ decomposedRealizer support ∧
  ¬ ConstitutivelySimple real true

/-- Holding the complete whole fixed blocks every proper-variation probe.
The diagnostic therefore must not demand the whole remain fixed too. -/
def WholeFixedControl : Prop :=
  ∀ a s t, state s whole = state t whole → ¬ ProperVariation state whole a s t

def leftSupport (_ : Factor) : Set Factor := {1}
def wholeSupport (_ : Factor) : Set Factor := {whole}
def leftResponse (s : Probe) (c : Bool) : Bool := if c then s.1 else !s.1

/-- A dormant right factor is real but response-invisible. This is an omission
test, not a claim that every dormant factor is undetectable on richer probes. -/
def OmitDetection : Prop :=
  WholePresented real true whole Set.univ wholeRealizer ∧
  ProperSupports real true whole Set.univ wholeRealizer leftSupport ∧
  SupportLocal Set.univ wholeRealizer leftSupport state leftResponse ∧
  ¬ ConstituentsDetectable real true whole Set.univ state leftResponse ∧
  ¬ SupportsCoverConstituents real true whole Set.univ wholeRealizer leftSupport

/-- Both factors affect responses, but the alleged left-only support is
insufficient. Detectability without locality does not establish coverage. -/
def OmitLocality : Prop :=
  WholePresented real true whole Set.univ wholeRealizer ∧
  ProperSupports real true whole Set.univ wholeRealizer leftSupport ∧
  ConstituentsDetectable real true whole Set.univ state response ∧
  ¬ SupportLocal Set.univ wholeRealizer leftSupport state response ∧
  ¬ SupportsCoverConstituents real true whole Set.univ wholeRealizer leftSupport

/-- Whole-state locality is compatible with effective proper factors omitted
from the support list. Proper-factor support cannot be silently dropped. -/
def OmitProperSupports : Prop :=
  WholePresented real true whole Set.univ wholeRealizer ∧
  SupportLocal Set.univ wholeRealizer wholeSupport state response ∧
  ConstituentsDetectable real true whole Set.univ state response ∧
  ¬ ProperSupports real true whole Set.univ wholeRealizer wholeSupport ∧
  ¬ SupportsCoverConstituents real true whole Set.univ wholeRealizer wholeSupport

def OrdinaryControls : Prop := WholeFactorControl ∧ DecomposedControl ∧ WholeFixedControl
def OmissionControls : Prop := OmitDetection ∧ OmitLocality ∧ OmitProperSupports

def simpleReal (_ : Bool) (_ : Unit) : Prop := True
def unitRealizer (_ : Bool) : Unit := ()
def index (c : Bool) : Bool := c
def evaluate (_ : Unit) (k s : Bool) : Bool := if k then !s else s
def indexedResponse (s c : Bool) : Bool := if c then !s else s

/-- One realizer, distinct indices and state-sensitive responses. The account
is extensionally exact and index-faithful, but the indices' metaphysical
warrant is not thereby supplied. Both foundations owe that further account. -/
def IndexedControl : Prop :=
  ConstitutivelySimple simpleReal true ∧
  (∀ c ∈ (Set.univ : Set Bool), simpleReal true (unitRealizer c)) ∧
  IndexedRoleAccount unitRealizer index evaluate indexedResponse ∧
  IndexFaithful evaluate ∧
  DifferentRoleProfiles Set.univ indexedResponse ∧
  ¬ UniformRoleIndex Set.univ index ∧
  (∀ c, ∃ s t, indexedResponse s c ≠ indexedResponse t c)

def constantEvaluation (_ : Unit) (_ s : Bool) : Bool := s
def constantRoleResponse (s : Bool) (_ : Bool) : Bool := s

/-- Distinct indices can have identical profiles if evaluation is not faithful.
The reverse implication in the role-index audit needs that extra premise. -/
def OmitIndexFaithfulness : Prop :=
  ConstitutivelySimple simpleReal true ∧
  (∀ c ∈ (Set.univ : Set Bool), simpleReal true (unitRealizer c)) ∧
  IndexedRoleAccount unitRealizer index constantEvaluation constantRoleResponse ∧
  ¬ IndexFaithful constantEvaluation ∧
  ¬ DifferentRoleProfiles Set.univ constantRoleResponse ∧
  ¬ UniformRoleIndex Set.univ index

def RoleControls : Prop := IndexedControl ∧ OmitIndexFaithfulness

end TruthCore.Causality.ActualizationConstituency.Control
