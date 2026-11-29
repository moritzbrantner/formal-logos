module

public import TruthCore.Causality.IntentionalUnity

/-!
# Actualization, constituent coverage, and differentiated explanatory roles

Analyst formulations, attribution deferred; continuation of #2187 and #2192.
The metaphysical relations and simplicity notion are reused unchanged. This
module adds mathematical tests of a proposed way to establish their OPEN
applications, not a definition of constituency by intervention or function.

A realizer can be the whole while several proper factors contribute to its
actuality. Accordingly, a response's support is a set of factors of its
realizer, not an assertion that each factor IS that realizer. Probes below
are admitted analytical configurations, not worlds, temporal changes, or
observations. Their availability for necessary, inseparable factors is OPEN.
The whole may change when a proper factor changes: fixing its complete
actuality as well would rule out the motivating composite cases.

Support locality and detection derive support coverage. Closure of the
selected realizer inventory under those supports is an additional, weaker
condition than requiring singleton supports. Only after that step does the
existing posterior-constitution theorem apply. A conditional root application
exposes each of these commitments separately. No cognition predicate occurs
in any criterion, so intentional and noncognitive applications bear the same
burden. Object incidence, being fully actual, and a complete state description
do not supply the constituent inventory or the direction of actualization.
-/

@[expose] public section

namespace TruthCore.Causality.ActualizationConstituency

open TruthCore.Explanation.PSRStrength (Arena)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.PossibiliaContent (RootsConstitutivelySimple)
open TruthCore.Causality.IntentionalUnity
open TruthCore.Causality.ImitabilityGrounding
  (FactPriorityAsymmetricAt FactPriorityTransitiveAt)
open TruthCore.Causality.IntentionalExemplarExtension.ObjectiveEminence
  (ConstitutivelySimple)

variable {W B F A C S V O K : Type}

/-- The designated whole is real and has an eligible specification. This
anchors the existing at-most-one-constituent sense without assuming it. -/
def WholePresented (real : B → A → Prop) (b : B) (whole : A)
    (eligible : Set C) (realize : C → A) : Prop :=
  real b whole ∧ ∃ c ∈ eligible, realize c = whole

/-- All represented constituents are actual at the selected world. This is
not pure act, absence of reception, or complete immediate indivisibility.
`actuality a` is the fact of the selected constituent's actuality. -/
def AllConstituentsActualAt (I : Arena W B F) (w : W)
    (real : B → A → Prop) (b : B) (actuality : A → F) : Prop :=
  ∀ a, real b a → I.holds w (actuality a)

/-- A probe changes factor `a` while preserving every other proper factor's
supplied state. The whole is deliberately exempt: a complete whole state
normally changes with its constituents. No metaphysical availability follows. -/
def ProperVariation (state : S → A → V) (whole a : A) (s t : S) : Prop :=
  state s a ≠ state t a ∧
    ∀ z, z ≠ whole → z ≠ a → state s z = state t z

/-- OPEN interpretation of support as proper intrinsic contributing factors
of the selected realizers. It records membership, not an actuality/priority
edge and not equality of a contributing factor with its complete realizer. -/
def ProperSupports (real : B → A → Prop) (b : B) (whole : A)
    (eligible : Set C) (realize : C → A) (support : A → Set A) : Prop :=
  ∀ c ∈ eligible, ∀ a ∈ support (realize c), real b a ∧ a ≠ whole

/-- OPEN sufficiency of the supplied support profile for each response.
Different responses can use different functions of the SAME support.
The condition is mathematical dependence, not by itself actualization. -/
def SupportLocal (eligible : Set C) (realize : C → A)
    (support : A → Set A) (state : S → A → V) (response : S → C → O) : Prop :=
  ∀ c ∈ eligible, ∀ s t,
    (∀ a ∈ support (realize c), state s a = state t a) →
      response s c = response t c

/-- OPEN detectability on the admitted probes: every proper real constituent
can vary alone among proper factors and change an eligible response. This is
not asserted of inseparable, necessarily fixed, dormant or redundant factors.
No inference from not being detectable to not being real is built in. -/
def ConstituentsDetectable (real : B → A → Prop) (b : B) (whole : A)
    (eligible : Set C) (state : S → A → V) (response : S → C → O) : Prop :=
  ∀ a, real b a → a ≠ whole → ∃ c ∈ eligible, ∃ s t,
    ProperVariation state whole a s t ∧ response s c ≠ response t c

/-- Every proper real constituent contributes to the support of some selected
realizer. This weaker coverage allows all selected realizers to be the whole. -/
def SupportsCoverConstituents (real : B → A → Prop) (b : B) (whole : A)
    (eligible : Set C) (realize : C → A) (support : A → Set A) : Prop :=
  ∀ a, real b a → a ≠ whole → ∃ c ∈ eligible, a ∈ support (realize c)

/-- OPEN local closure of a presentation: each contributing factor of each
selected realizer has an eligible specification realizing THAT factor. This
does not demand that the original response has an atomic realizer. Its warrant
requires exposing the realizer's actualization structure, not renaming a state. -/
def RealizersClosedUnderSupport (eligible : Set C) (realize : C → A)
    (support : A → Set A) : Prop :=
  ∀ c ∈ eligible, ∀ a ∈ support (realize c), ∃ d ∈ eligible, realize d = a

/-- Stronger candidate: each supporting factor is identical with its selected
realizer. A compound whole fails this even with perfectly local responses.
It is tested for strictness, not assumed in the root application. -/
def SingletonRealizerSupports (eligible : Set C) (realize : C → A)
    (support : A → Set A) : Prop :=
  ∀ c ∈ eligible, ∀ a ∈ support (realize c), a = realize c

/-- Under #2192's SAME posterior/contribution background and a presented real
whole, exhaustive equality-coverage is equivalent to constitutive simplicity.
This audits relocation of warrant; it does not rule out independently supported
coverage. It assumes no cognition or source-level interpretation. -/
def CoverageAuditLaw : Prop :=
  ∀ (W B F A C : Type) (I : Arena W B F) (w : W)
    (real : B → A → Prop) (b : B) (whole : A) (eligible : Set C)
    (realize : C → A) (specification : C → F) (target : F),
    FactPriorityAsymmetricAt I w → FactPriorityTransitiveAt I w →
    PosteriorSpecificationsAt I w eligible specification target →
    DistinctRealizersContributeAt I w real b whole eligible realize specification target →
    WholePresented real b whole eligible realize →
      (RealizersCoverConstituents real b eligible realize ↔ ConstitutivelySimple real b)

/-- Detection and locality cover supporting factors. Closure then supplies
equality-coverage, with the whole handled separately. Singleton support is a
sufficient but stronger route to that closure. All applications stay OPEN. -/
def SupportCoverageLaws : Prop :=
  (∀ (B A C S V O : Type) (real : B → A → Prop) (b : B) (whole : A)
      (eligible : Set C) (realize : C → A) (support : A → Set A)
      (state : S → A → V) (response : S → C → O),
    ProperSupports real b whole eligible realize support →
    SupportLocal eligible realize support state response →
    ConstituentsDetectable real b whole eligible state response →
      SupportsCoverConstituents real b whole eligible realize support) ∧
  (∀ (B A C : Type) (real : B → A → Prop) (b : B) (whole : A)
      (eligible : Set C) (realize : C → A) (support : A → Set A),
    WholePresented real b whole eligible realize →
    SupportsCoverConstituents real b whole eligible realize support →
    RealizersClosedUnderSupport eligible realize support →
      RealizersCoverConstituents real b eligible realize) ∧
  (∀ (A C : Type) (eligible : Set C) (realize : C → A) (support : A → Set A),
    SingletonRealizerSupports eligible realize support →
      RealizersClosedUnderSupport eligible realize support)

/-- With proper supports, a presented whole and support coverage fixed,
support closure is equivalent to exhaustive realizer coverage. Decomposing
the obligation identifies evidence needed; it does not manufacture warrant. -/
def SupportClosureAuditLaw : Prop :=
  ∀ (B A C : Type) (real : B → A → Prop) (b : B) (whole : A)
      (eligible : Set C) (realize : C → A) (support : A → Set A),
    ProperSupports real b whole eligible realize support →
    WholePresented real b whole eligible realize →
    SupportsCoverConstituents real b whole eligible realize support →
      (RealizersClosedUnderSupport eligible realize support ↔
        RealizersCoverConstituents real b eligible realize)

/-- A scope cost of the support proposal: a simple bearer with a presented
real whole has no proper real supports. Locality then makes each eligible
response constant across ALL supplied probes. Distinct roles may still have
distinct constants. A root application must hold recipient/respect variation
fixed in the probe carrier, or represent it in the role index. The active
indexed controls do not satisfy this stronger support bundle. -/
def SimpleSupportConstancyLaw : Prop :=
  ∀ (B A C S V O : Type) (real : B → A → Prop) (b : B) (whole : A)
      (eligible : Set C) (realize : C → A) (support : A → Set A)
      (state : S → A → V) (response : S → C → O),
    ConstitutivelySimple real b → WholePresented real b whole eligible realize →
    ProperSupports real b whole eligible realize support →
    SupportLocal eligible realize support state response →
      ∀ c ∈ eligible, ∀ s t, response s c = response t c

/-- A proposed account retains its formal/relational index explicitly. One
uniform evaluation rule takes a realizer and that index. This is exact response
adequacy for the represented profiles, not explanatory adequacy simpliciter. -/
def IndexedRoleAccount (realize : C → A) (index : C → K)
    (evaluate : A → K → S → O) (response : S → C → O) : Prop :=
  ∀ s c, response s c = evaluate (realize c) (index c) s

/-- All selected roles use the same index. This is a further substantive
restriction, not a consequence of one real source or one intellectual act. -/
def UniformRoleIndex (eligible : Set C) (index : C → K) : Prop :=
  ∀ c ∈ eligible, ∀ d ∈ eligible, index c = index d

/-- Some selected pair has genuinely different response profiles. -/
def DifferentRoleProfiles (eligible : Set C) (response : S → C → O) : Prop :=
  ∃ c ∈ eligible, ∃ d ∈ eligible, ∃ s, response s c ≠ response s d

/-- Conditional pronged result with exact represented adequacy: a selected
response difference forces real-constituent plurality, failure of the proposed
account, or differing formal/relational indices. The third horn is a demand
for a justified differentiation, NOT certification of its metaphysical warrant.
The horns need not be exclusive. Both kinds of foundation face the same law. -/
def RoleGroundTrilemmaLaw : Prop :=
  ∀ (B A C K S O : Type) (real : B → A → Prop) (b : B)
    (eligible : Set C) (realize : C → A) (index : C → K)
    (evaluate : A → K → S → O) (response : S → C → O),
    (∀ c ∈ eligible, real b (realize c)) → DifferentRoleProfiles eligible response →
    (¬ ConstitutivelySimple real b ∨
      ¬ IndexedRoleAccount realize index evaluate response ∨
      ∃ c ∈ eligible, ∃ d ∈ eligible, index c ≠ index d)

/-- A fixed realizer separates different indices by their response profiles.
This is an additional interpretation, not supplied by functional adequacy. -/
def IndexFaithful (evaluate : A → K → S → O) : Prop :=
  ∀ a k l, (∀ s, evaluate a k s = evaluate a l s) → k = l

/-- Index uniformity gives agreement when realization is intrinsic, the bearer
is simple and the represented account is adequate. -/
def UniformRoleLaw : Prop :=
  ∀ (B A C K S O : Type) (real : B → A → Prop) (b : B)
    (eligible : Set C) (realize : C → A) (index : C → K)
    (evaluate : A → K → S → O) (response : S → C → O),
    ConstitutivelySimple real b → (∀ c ∈ eligible, real b (realize c)) →
    IndexedRoleAccount realize index evaluate response → UniformRoleIndex eligible index →
      ∀ c ∈ eligible, ∀ d ∈ eligible, ∀ s, response s c = response s d

/-- On the SAME simple intrinsic adequate account, if evaluation separates
indices, demanding uniform indices is equivalent to demanding no response
difference. This equivalence does not exclude independently warranted index
uniformity, but the re-presentation supplies no additional warrant itself. -/
def RoleIndexAuditLaw : Prop :=
  ∀ (B A C K S O : Type) (real : B → A → Prop) (b : B)
    (eligible : Set C) (realize : C → A) (index : C → K)
    (evaluate : A → K → S → O) (response : S → C → O),
    ConstitutivelySimple real b → (∀ c ∈ eligible, real b (realize c)) →
    IndexedRoleAccount realize index evaluate response → IndexFaithful evaluate →
      (UniformRoleIndex eligible index ↔ ¬ DifferentRoleProfiles eligible response)

/-- Data for an application at the existing actual roots. This introduces no
new causal or grounding relation. `target` must denote the SAME intrinsic
actuality in posteriority and contribution; rootness itself does not establish
that interpretation or identify an operation with the root's being. -/
structure Presentation (B A C F S V O : Type) where
  whole : B → A
  eligible : B → Set C
  realize : B → C → A
  specification : B → C → F
  target : B → F
  support : B → A → Set A
  state : B → S → A → V
  response : B → S → C → O

def RootsHaveWholePresentations (m : Profile W B) (w : W) (real : B → A → Prop)
    (D : Presentation B A C F S V O) : Prop :=
  ∀ b, ActualRoot m w b → WholePresented real b (D.whole b) (D.eligible b) (D.realize b)

def RootSpecificationsPosterior (m : Profile W B) (I : Arena W B F) (w : W)
    (D : Presentation B A C F S V O) : Prop :=
  ∀ b, ActualRoot m w b →
    PosteriorSpecificationsAt I w (D.eligible b) (D.specification b) (D.target b)

def RootRealizersContribute (m : Profile W B) (I : Arena W B F) (w : W)
    (real : B → A → Prop) (D : Presentation B A C F S V O) : Prop :=
  ∀ b, ActualRoot m w b → DistinctRealizersContributeAt I w real b (D.whole b)
    (D.eligible b) (D.realize b) (D.specification b) (D.target b)

/-- Root-scoped proper support and response locality, both explicitly stated.
No claim identifies these analytical profiles with metaphysical possibilities. -/
def RootsHaveLocalSupports (m : Profile W B) (w : W) (real : B → A → Prop)
    (D : Presentation B A C F S V O) : Prop :=
  ∀ b, ActualRoot m w b →
    ProperSupports real b (D.whole b) (D.eligible b) (D.realize b) (D.support b) ∧
    SupportLocal (D.eligible b) (D.realize b) (D.support b) (D.state b) (D.response b)

def RootConstituentsDetectable (m : Profile W B) (w : W) (real : B → A → Prop)
    (D : Presentation B A C F S V O) : Prop :=
  ∀ b, ActualRoot m w b → ConstituentsDetectable real b (D.whole b)
    (D.eligible b) (D.state b) (D.response b)

def RootRealizersSupportClosed (m : Profile W B) (w : W)
    (D : Presentation B A C F S V O) : Prop :=
  ∀ b, ActualRoot m w b →
    RealizersClosedUnderSupport (D.eligible b) (D.realize b) (D.support b)

end TruthCore.Causality.ActualizationConstituency
