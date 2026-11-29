# Actualization, constituent coverage, and explanatory grounds

## Scope and assessment (2026-11-29)

This continues [#2187](https://github.com/moritzbrantner/formal-logos/pull/2187)
and [#2192](https://github.com/moritzbrantner/formal-logos/pull/2192), from
baseline `24e67d99405783879dd2bd65cd2420c989773434`. The owning
[attempt](../../corpus/attempts/655bab5b-b97d-4fed-9b2d-cff30f92ff0a.json)
records this continuation; the [prior attempt](../../corpus/attempts/82832441-1450-4b68-a714-1b70e46b7406.json)
retains its earlier assessment. The targets remain constitutive simplicity
[`f4180d0c`](../../corpus/statements/f4180d0c-1759-4cc5-a4ab-5e7b36c408b0.json),
recognition [`d1fb6414`](../../corpus/statements/d1fb6414-976e-4833-908d-17787cca2502.json),
and cognition [`3b40009e`](../../corpus/statements/3b40009e-1c56-4cce-86ba-1980fd2cb9a7.json).
All new formulations are analyst proposals; attribution is deferred.

**Assessment:** actual constitutive contribution is a defensible
sufficient diagnostic of a proper constituent. Different explanatory roles
alone do not establish different intrinsic actualizers. The useful additional
distinction is between a factor contributing to a selected realizer and that
factor being identical with the realizer. Detection can support the former;
an explicit closure condition is needed for exhaustive realization of the
constituents. Neither the decomposition of coverage nor the description of
roles by indices supplies independent warrant by itself. No simplicity
advantage for simple intellect over the strongest A4 account follows from
these criteria without further application evidence.

The definitions and laws are in
[`ActualizationConstituency.lean`](../../TruthCore/Causality/ActualizationConstituency.lean).
All eleven registered results pass the focused Lean build, theorem binding,
Comparator and independent NanoDa checks. The older
[posterior-constitution result](../../corpus/results/697e2177-62a3-4c3c-b7c3-c4032f2bcf7a.json)
and [identity/ranking result](../../corpus/results/28f1b4f2-2468-4382-99ae-97498f1a98e0.json)
are reused. These checks certify the formal consequences; their philosophical
applications remain the explicitly stated obligations below. The root
application restates its conclusion in the sense of #2190 (§7), so it is
connected to `f4180d0c` without supporting it.

## 1. What actualization can establish

A proper intrinsic factor counts as a constituent when its own actuality
helps constitute the very actuality being explained. Ordinary assembly and
operation through component capacities give this diagnostic its limited
rationale: an independently identified factor supplies something required
for this composite or operation to be actual. The inference is from that
actualizing role, not from several predicates, an irredundant description,
or the number of effects. Temporal priority, detachable existence, and an
external efficient producer are not required by the diagnostic.

The universal converse remains **OPEN**: every proper real constituent must
contribute through the selected constitutive-priority relation. The
[existing composition audit](composition-causal-scope.md#positive-warrant-versus-the-strongest-same-bearer-alternative)
distinguishes constitution from efficient production of esse. A constituent
of an operation need not explain its bearer's existence. An external object
can explain the correctness of a cognition without constituting the knower.
Necessary covariance identifies neither explanatory direction nor a
productive contribution.

The same distinction prevents an equivocation about actuality.
`AllConstituentsActualAt` says that all represented constituents are actual
at one world. A functioning composite can meet that condition. It does not
say that the bearer lacks passive receptivity, receives no actuality, or is
pure act in a stronger metaphysical sense. This calibration therefore defeats
an inference from simultaneous actuality to simplicity; it does **not**
refute arguments that separately connect composition to potency or reception.
Those arguments retain their own substantive bridges.

## 2. Support coverage is weaker than equality coverage

The existing `RealizersCoverConstituents` requires every real constituent to
equal the realizer of an eligible specification. The new
`SupportsCoverConstituents` requires only that each proper real constituent
belong to the support of some eligible realizer. A complete whole can realize
several responses while its support contains several proper factors.

`SupportCoverageLaws` separates three steps:

1. `ProperSupports`, `SupportLocal`, and `ConstituentsDetectable` yield
   support coverage.
2. Support coverage, `WholePresented`, and
   `RealizersClosedUnderSupport` yield the existing equality coverage.
3. `SingletonRealizerSupports` is a sufficient condition for support
   closure, but is stronger than closure and is not required by the proposed
   root application.

These premises have different meanings. `ProperSupports` restricts the
support members to real constituents distinct from the designated whole.
`SupportLocal` says that agreement on those supplied states preserves the
response. This is a sufficiency condition, not minimality: a support can
contain factors unused by a particular response. Nor is mathematical
dependence itself a constitutive-priority edge. `ConstituentsDetectable`
requires each proper real constituent to affect some eligible response under
an admitted isolated variation. The proof shows that a changed response
must involve a changed support coordinate; every other relevant coordinate
was held fixed, leaving the selected constituent.

The probes are **analytical configurations**, not possible worlds, observed
interventions, or temporal changes. `ProperVariation` fixes all other indexed
states except the whole's. No theorem makes the probes metaphysically
available for necessary or inseparable factors. An actualization analysis
could justify an analytical decomposition without literal removability, but
must explain why its factor assignments and response laws track the target's
constitution. A dormant or redundant factor may also fail the chosen
detection test. Failure of detection does not establish unreality.

### A restrictive consequence for the probe domain

Independent semantic review identified a cost of the exact support proposal.
`SimpleSupportConstancyLaw` exposes it: simplicity and a real presented whole
exclude every member of every proper support. `SupportLocal` then makes each
eligible response constant across **all** configurations in `S`. Different
roles in `C` may still have different constant responses. This does not exclude
many determinate objects or modes at one fixed actuality.

Consequently, the active one-realizer role control below is **not** an instance
of the full root-support bundle. It tests the weaker `IndexedRoleAccount`.
An application of the stronger bundle must hold external recipient and respect
variation fixed in `S`, or represent it in the role parameter `C`; otherwise
its locality premise is false when such variation changes a response. The
choice must preserve the original explanandum and response adequacy. It is
not legitimate to evade this cost by arbitrarily shrinking the probe space:
with no informative variations, detectability of every proper constituent is
a substantive claim excluding all the factors that the space cannot expose.
Both intellectual and A4 accounts owe the same justification for the scope and
completeness of these analytical probes.

## 3. The whole-realizer calibration and the extra closure premise

Consider two proper factors with Boolean states `left` and `right`. The
complete whole state is their pair. One response computes `left AND right`;
another computes `left OR right`. Assign the whole as the realizer of both
responses and both proper factors as its support. Each factor is effective:
changing it while holding the other fixed can change a response. The
responses depend on the complete whole state, yet their selected realizer
equals neither proper factor.

The verified control supplies a counterexample to replacing support coverage by
equality coverage. It also explains why a probe must allow the complete whole
state to change. Holding that state fixed while changing one of its factors
would either make the probe inconsistent with this interpretation or use an
incomplete whole description. The example calibrates a functional
architecture; it does not certify a metaphysically simple or ultimate source.

Closure has a more defensible scope than atomic realization. It permits the
original responses to keep the whole as their realizer while further eligible
specifications realize each supporting factor. Singleton support instead
requires every support member to equal the original selected realizer.
A whole supported by two distinct factors fails that stronger condition.
A composite can nevertheless have a presentation closed under its supports;
closure by itself is not a definition of simplicity.

The difficult application is retaining the **same** eligibility and actuality
interpretation after exposing those factors. Adding an index that names a
factor does not establish that its associated actuality fact is posterior
to the target. In the prior law, that very fact must also express the
proper realizer's constitutive contribution. A posterior fact that a factor
is described or apprehended cannot silently replace the actuality through
which it constitutes the target. This restriction applies equally to
cognitive representations and noncognitive determinations.

## 4. Audit of relocated assumptions

`CoverageAuditLaw` makes the earlier residual burden explicit. On #2192's
strict, transitive priority background, with specification posteriority,
guarded proper-realizer contribution, and a real whole that is presented by
an eligible specification, equality coverage is equivalent to constitutive
simplicity. The forward direction uses the existing posterior-constitution
law; the reverse uses simplicity to identify every real constituent with
the presented whole.

`SupportClosureAuditLaw` identifies a second relocation. Under proper supports,
a presented whole, and support coverage, closure is equivalent to equality
coverage. Combining the two audits under their complete joint background
leaves closure equivalent to the simplicity sought. Splitting the problem
into detection, locality, and closure does not by itself add warrant.

These are dependency audits, not objections to conditional reasoning or to
independently supported equivalent premises. Independent evidence that the
presentation exposes the actual constituent structure could warrant closure.
What would be circular is defending closure only because the root must be
simple, or defending every newly exposed factor's posteriority solely by
calling it a derivative specification. The proposed root-scoped predicates
keep those obligations separate; actual rootness supplies none of them by
definition.

## 5. Different roles and different grounds

`IndexedRoleAccount` represents a response as the evaluation of a realizer,
a formal or relational index, and an analytical configuration. It asserts
exact agreement with the represented responses. It does not establish an
adequate metaphysical explanation, and the evaluation's direct configuration
argument is not restricted by this account alone.

`RoleGroundTrilemmaLaw` states the relevant conditional: if selected realizers
are real constituents and two selected responses differ at the same
configuration, then constitutive simplicity fails, the proposed indexed
account fails, or some selected indices differ. The alternatives need not be
exclusive. The third alternative preserves a real explanatory question:
what licenses the differentiating indices? It is neither an explanation by
itself nor a concession that those indices are proper constituents.

An active readout example isolates the disputed inference. Give two roles
the same realizer and distinct Boolean indices. At each Boolean configuration,
one role returns the configuration and the other its negation. Each role
responds to configuration changes, and their profiles differ despite identical
realization. That is an exact counterexample to the bare logical rule that different
responses require different realizers. It does not explain the indices'
content, make their differentiation intrinsic, or establish that such a
profile suffices for cognition or objective value. Ordinary relational
predication supplies the limited rationale: one magnitude can exceed one
comparator and fall below another without opposed intrinsic actualizers.

`UniformRoleLaw` adds the missing restriction explicitly. With simplicity,
intrinsic realizers, and an adequate represented account, equal role indices
force equal response profiles. A distinct output under the same realizer
and same index is impossible by substitution. A role-dependent readout has
not satisfied that same-index condition merely because its bearer is one.

`RoleIndexAuditLaw` adds `IndexFaithful`: for a fixed realizer, agreement at
every configuration identifies the indices. Under that further assumption,
index uniformity is equivalent to absence of role-profile differences on the
same simple, intrinsic, adequate account. Thus imposing uniformity is not a
new explanation of why the profiles should agree. Independent warrant for
uniformity remains possible, but cannot consist solely in the desired
absence of differentiation.

## 6. Equal application to intellect and A4

The relevant A4 rival makes determinate formal or dispositional modes
derivative from one nature while denying that those modes are apprehended.
Mind-independence is not independence from that nature. The intellectual
account makes intentional-presence facts depend on apprehension while
distinguishing the objects from the act. Both can therefore claim derivative
specifications; both must establish the actuality, coverage, and explanatory
direction needed by the constitutive argument.

An ordinary comparison motivates distinguishing an act from its objects.
It does not establish that the act lacks intrinsic representations, that
all possible objects are distinctly known in one absolutely simple act,
or that the act explains the objects' possibility. One natural power's
different manifestations similarly motivate retaining recipient and
respect indices. They do not establish a prior basis for every nonactual
recipient or a value ranking. The restriction on each example is the same:
it challenges role-counting, but does not demonstrate the source-level
realization claimed by either account.

The remaining commitments differ without admitting an arbitrary cost score:

- **Formal differentiation** owes determinate, mind-independent specifications
  and an account of why their distinction is not a plurality of proper
  actualizers. Calling a distinction formal supplies no such account.
- **Virtual differentiation** owes one power's determinate manifestation
  profile, a basis for nonactual recipient conditions, and productive
  relevance. Several manifestations do not automatically supply several
  real powers; a bare power label does not specify the manifestations.
- **Intentional differentiation** owes actual apprehension with determinate
  content and an account of one complete cognitive actuality. Explaining
  intentional presence through apprehension does not establish the act's
  simplicity or explain possibility and value merely by apprehending them.

Each may defend a primitive profile. The issue is its content, scope,
explanatory work, and substantive defeaters, rather than a requirement for an
endlessly prior proof. The
[earlier calibration and source-navigation leads](causal-perfection-transfer.md#4-calibration-and-the-strongest-standing-alternatives)
remain available, including the q.15 and Scotus d.8 discussions; the
[composition audit](composition-causal-scope.md) retains the q.3 context.
This continuation makes no new historical attribution.

## 7. Exact connection to the existing routes

The [frozen Challenge](../../TruthCore/Results/Causality/ActualizationConstituency/Challenge.lean),
[Solution](../../TruthCore/Results/Causality/ActualizationConstituency/Solution.lean),
[finite control proofs](../../TruthCore/Results/Causality/ActualizationConstituency/ControlProofs.lean),
and [owning batch specification](../../specs/actualization-constituency.toml)
keep the logical consequences independently inspectable.
`rootsSimpleFromActualization` targets the existing `f4180d0c` statement;
it does not define a new, weaker simplicity. Its sufficient bundle is:

| Input | Exact obligation at the selected world and each actual root |
| --- | --- |
| `FactPriorityAsymmetricAt` and `FactPriorityTransitiveAt` | The one fact-priority relation is strict and transitive. |
| `RootsHaveWholePresentations` | A real whole has an eligible realizer specification. |
| `RootSpecificationsPosterior` | Every eligible specification fact follows the fixed target actuality. |
| `RootRealizersContribute` | Every eligible proper real constituent contributes to that SAME target through its assigned fact. |
| `RootsHaveLocalSupports` | All supports contain proper real constituents, and their supplied states suffice for responses. |
| `RootConstituentsDetectable` | Every proper real constituent changes an eligible response under an admitted isolated variation. |
| `RootRealizersSupportClosed` | Every supporting factor itself has an eligible realizer specification in that same presentation. |

These are eight registered premises, since the two priority properties are
separate. The theorem first derives support coverage, then equality coverage,
then reuses #2192's posterior-constitution law. This is a sufficient bundle,
not a claim of global minimality. It neither establishes a root's existence
or necessity nor identifies the source's being with an operation's actuality.
The supplied ontic profiles and target interpretation require a coherent
application; the formal consequence does not establish that alignment.

**The bundle restates its conclusion (#2190).** No record fixes the
presentation `D`; it is representation apparatus. With `D` and its carrier
types existentially closed and the two priority properties held fixed,
[`presentationIffRootsSimple`](../../TruthCore/Results/Causality/ActualizationConstituency/Restatement.lean)
proves that the six presentation premises hold exactly when every actual root
is constitutively simple. It has three side conditions: the constituent carrier
is inhabited, each actual root has a real constituent, and each actual root's
existence fact strictly explains some fact. The converse witness is an intended
model of the recorded meaning of `Presentation` (definition `d9b8c61c`). Its target is the
root's own existence fact. Its single specification is a posterior fact (an
idea or a derivative mode) realized by the root's sole constituent. Its
contributing-factor supports are empty and its responses constant, as
`SimpleSupportConstancyLaw` shows any simple-root model of the bundle must be.
Detectability and closure hold vacuously, and contribution is guarded by
distinctness from the whole. No part of the recorded meaning of `D` excludes
this witness, so the case differs from `5ae23956` (#2202). The coverage and
closure audits already show the same thing step by step.

Result `8352638b` therefore carries a `restates_conclusion` marker that cites
this lemma, and bind-check verifies the marker. The frontier treats it like a
transcription: `f4180d0c` closes through it only by rule (d), once all eight
premises are closed, and it stays an open premise until then. The derivation
still identifies the obligations that a non-restating route would have to
meet, namely an independently fixed presentation whose coverage, closure and
probe scope are warranted without assuming simplicity.

The role and coverage diagnostics are linked as tests of the existing
simplicity and cognition routes. They supply no derivation of `d1fb6414` or
`3b40009e`, and no change to the in-root purity obligation. In particular,
conditional simplicity does not establish apprehension or the possession of
every pure perfection.

## 8. Remaining cruxes and reopening conditions

The first unresolved question is whether a source's determinate modal/value
profile is constituted through proper actualizing factors or belongs to its
whole actuality. A source-level investigation would change the assessment
by identifying an actual factor and its contribution to the same target, or
by justifying a complete presentation and its coverage without assuming the
desired simplicity. To discriminate the accounts, it must explain why the
counterpart cannot meet the same justified condition.

More specific tests are available:

1. **Actualization and coverage:** provide an independently motivated inventory
   of a proposed source's proper actualizers, explain why the selected probes
   expose every such factor, and justify support closure while preserving the
   same specification facts and target. Showing one omitted, inseparable, or
   undetectable constituent would defeat that coverage application.
2. **Explanatory direction:** show that the relevant factor-actuality facts are
   posterior to the very actuality they would constitute, using one defended
   relation. An operation-level dependency or an intentional-presence fact is
   not yet that result about the source's being.
3. **Role differentiation:** identify the content and ontological status of
   the indices required by the actual response profile. Evidence that those
   indices are proper actualizers would support composition; a defended
   account of their derivation from one actuality would support the rival
   reply. Neither their distinct labels nor an assigned readout decides this.
4. **Cognition:** independently explain why admissible source-level
   differentiation requires apprehension. Even a successful simplicity test
   does not entail recognition or cognition without that bridge. Restating
   `d1fb6414`, `3b40009e`, or the non-real-containment criterion supplies no
   additional reason.

The verified root application derives `f4180d0c` from the complete declared
bundle, but with the presentation free that bundle restates the conclusion
(§7). It is therefore no conditional support option, and `f4180d0c` stays
open. Its application premises remain open as well. The recognition and cognition
targets, actual-root apprehension, and the pure-perfection applications remain open. A new matched
consistency table, a larger object inventory, or another name for coverage
would not answer these tests.

## Certification and frontier

The original ten Challenges were committed before Solution work; the
constancy consequence was frozen separately before its proof. Canonical
proof-discovery sweeps reported no errors or likely transcriptions. The
focused build, all eleven affected bindings, and all eleven Comparators
passed, each with independent NanoDa checking enabled. A fresh independent
semantic challenge accepted the complete synthesis with qualifications after
the constancy restriction was exposed. The attempt records the precise
reviewed revision, identical publication tree, and scope of that acceptance.

The independent semantic challenge of 2026-11-29 required a #2190
adjudication of the root application, and the restatement marker of §7 is its
repair. With the marker the computed frontier no longer closes `f4180d0c`
through this result. `f4180d0c` stays an open premise, and the result's
provenance is `restates_conclusion` (connected only). Its eight explicit inputs
reach the root only through this restating argument. Recognition, cognition
and pure-perfection conclusions receive no discharge. The audits, controls and
role results are placed diagnostics, and each `tests` note says which premise
or step of which route it calibrates.
