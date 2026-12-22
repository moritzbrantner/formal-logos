# Local truthmakers versus one ground of a necessary existential disjunction (#485)

This note records the first slice of #485. The theorem is `disjunctionGroundMap` in
`TruthCore.Results.Explanation.DisjunctionGround.Solution`. Its vocabulary is in
`TruthCore.Explanation.DisjunctionGround` and reuses the arena of
`TruthCore.Explanation.PSRStrength` (#755). The theorem is zero-axiom. It establishes
conditional consequence and the satisfiability of encoded bundles. It does not establish
any grounding principle, the metaphysical possibility of any model, or any premise on a
root route. No source claim is added. The grounding literature listed on #485 (Merlo,
Trogdon, Leuenberger, Richardson) and the Pruss and van Inwagen material on the Big
Conjunctive Contingent Fact were not read for this work, so nothing below is attributed
to them. [Research record](../../corpus/attempts/disjunction-ground-485.json)

## The question

The alternating model of #445 (`NECESSARY-INDIVIDUAL-ALTERNATING`) has
`□(E a ∨ E b)` with neither `□ E a` nor `□ E b`. #485 asks what, if anything, must
ground that necessity, and whether grounding it requires a necessarily existing
individual.

## The relations kept apart

All four are read at a world `v` of the arena and concern the existential fact `d`
(`ExistentialFact`: `d` is true exactly where some candidate exists).

- **Local ground** (`LocallyGrounded`, `□ ∃ r`). In ordinary language: wherever
  something exists, there is some answer to "why does something exist here?". The
  example is a world-local truthmaker: at world `false` the existence of `false`, at
  world `true` the existence of `true`.
- **Uniform ground** (`UniformGround`, `∃ r □`). One answer that serves at every
  accessible world. The example is a necessary law, or the existence of one necessary
  individual. The counterexample is the truthmakers model, which has local grounds and
  no uniform ground. This is the same quantifier shift that #445 certified for
  existence. Here it is certified for reasons.
- **Instance reading** (`InstanceGrounding`). Every reason for `d` is some individual's
  existence fact. This is the usual truthmaker reading, on which an existential fact is
  grounded by an instance. The counterexample is the `lawGround` model, in which an
  abstract law that is no one's existence fact is the reason.
- **Efficient producer** (`Ontic.Causes`). This is never inferred from `explains`. None
  of the six models has any causation.

`explains` keeps the bare `PSRStrength` reading (DEF-PSR-STRENGTH-REASON), "admitted
as a reason why". No structural property is assumed. Factivity (`Factive`), coherence of
existence facts (`Coherent`) and necessitation (`Necessitating`) are listed hypotheses
or model properties. Transitivity, asymmetry and well-foundedness play no role.
DISAMB-DISJUNCTION-GROUND records the four senses and shows that no result passes from
one to another.

## What is proved

1. `UniformGround → LocallyGrounded`. Under factivity, local grounds make `d` true
   at every accessible world, so `d` is necessary.
2. Under factivity, coherence and the instance reading, local grounds give an existing
   individual at every accessible world. This is necessary population, de dicto.
3. **Bridge theorem.** Factivity, coherence, the instance reading, `Access a a` and a
   uniform ground together give `NecessaryBeing` at `a`. That is an actually existing
   individual that exists at every world accessible from `a`. The proof is not a
   transcription: the uniform reason is shown to be one fixed individual's existence
   fact, and factivity and coherence then carry that individual's existence to every
   accessible world.
4. **Fork**, assuming excluded middle. Under factivity, coherence and `Access a a`, a
   uniform ground is either a reason that is no individual's existence fact (the
   abstract-rule horn) or there is a necessary being. The horns are not claimed to
   exclude each other: a model with both a law and a necessary bearer would satisfy
   both.

## Models (each at world `false`, two worlds, two rigid individuals)

| model | deletes | uniform ground | necessary being | notes |
|---|---|---|---|---|
| `truthmakers` | uniform ground | no | no | local, factive and necessitating instance grounds; `d` is necessary and `E false` is contingent |
| `lawGround` | instance reading | yes (law) | no | the law is necessary and necessitating; no causation |
| `nonfactive` | factivity | yes | no | the reason `E false` is false at world `true` |
| `incoherent` | coherence | yes | no | existence facts are true where their individual is absent |
| `unseenActual` | `Access a a` | yes | no | `true` exists at every world accessible from `false` but not at `false` |
| `fixedBearer` | nothing | yes | yes | the necessary individual grounds `d` and causes nothing; the contingent individual `false` has no cause |

The first five models each keep every other premise of the bridge theorem together
with "no necessary being". They therefore certify that the six-member bundle {factive,
coherent, instance reading, `Access a a`, uniform ground, no necessary being} is an
inclusion-minimal inconsistent core. `fixedBearer` shows that the bridge's premises are
jointly satisfiable, so the theorem is not vacuous.

## Answers to the #485 research cases

1. **Baseline.** The `truthmakers` model reproduces the #445 alternating existence
   extension inside the reason arena. It is a second model with the same existence
   pattern, not a second copy of the #445 semantics, because it adds facts and reasons.
2. **Quantifier and grounding gap.** Local grounds do not give a uniform ground. A
   uniform ground is not an efficient producer: no model has causation.
3. **Scope of necessitation.** Necessitating reasons do not supply a necessarily
   existent ground. Both `truthmakers` and `lawGround` are `Necessitating` and have no
   necessary being. The separate guard, that a necessary reason that necessitates a
   particular contingent disjunct is incoherent, is already certified on main as
   `contingentExcludesNecessaryNecessitatingReason`
   (`TruthCore.Causality.BruteFoundationExplanations`) and in `PSR-COLLAPSE-CORE`. It is
   not reproved here.
4. **Strongest rival.** The `lawGround` model is a coherent stipulative model of a
   necessary abstract rule that guarantees a member of the roster exists, with no
   necessary individual. What a theist argument must add to exclude it is exactly the
   instance reading, or some other premise that turns a uniform ground into a bearer.
   That premise is open.
5. **Minimal contradictory core.** This is the six-member core above.

## Open premises and remaining #485 scope

- **Open.** Whether the necessity of the existential fact needs any uniform ground at
  all. An Oppy-style rival takes local grounds as enough, which is the `truthmakers`
  model. The instance reading as a constraint on grounds is also open, and the
  `lawGround` rival denies it. Neither is defended here.
- **Not done in this slice.** These items come from the investigation comments on #485:
  the finite all-contingent explainer elimination, the `ℕ` prefix countermodel, the
  totality and distribution route, the directedness and Zorn bridges, and the
  well-founded deterministic propagation theorem. The totality route is partly covered
  on main by `PSR-COLLAPSE-CORE`, `BCCF-DERIVATIVE-REPLY` and `STOPPING-POINT-MAP`.
- **Root frontier.** No change. The map has no premises and no root-path statement
  consumes it.

## Truthmaker theory profiles (#941)

### Source read and interpretation boundary

The complete four-page author manuscript of Trenton Merricks, *Précis of Truth
and Ontology* (2011), was pinned twice, materialized and read, including the
surrounding argument summaries. The author-hosted PDF and Wayback capture
20240413232124 have identical bytes and extracted text. The claim locators are
physical manuscript pages; the journal pagination is 184–186. The book itself
was not read. No inference from the précis to a complete historical theory is
claimed.

- Physical p.1 defines Truthmaker as every truth having some entity that makes
  it true. This reports the doctrine, not Merricks's endorsement. A policy over
  every formal world is an analyst modal interpretation, not a quantifier
  literally stated by that sentence.
- Physical p.1 gives a **partial necessary condition**: maker and proposition
  existence jointly guard necessitation of truth. Dropping proposition
  existence would strengthen this. Our rigid fact labels therefore require a
  separate availability interpretation; `MakerNecessitation` is explicitly an
  analyst framework property, not that exact sourced statement.
- Physical p.2 reports the negative-existential argument and its rejection of
  Truthmaker. This is a source commitment; neither its truth nor the book's
  detailed argument is mechanically certified here.
- Physical p.3 retains a demand for truthmakers only for truths about mere
  existence, while refusing to call this a successful curtailed Truthmaker
  doctrine. That class can include general existential truths. Our
  `ExistenceScope`, containing only `A.exist b` labels, is narrower; it is not
  silently identified with Merricks's whole class. The negativeArena's positive
  fact is a mere-existence instance, not an exhaustive analysis of his thesis.

These four source statements are prose-only and retain their own identities.
The conditional configurations below are analyst propositions. Source fidelity,
interpretation and formal verification have different authorities.

### One arena, three scope policies

`TruthmakerTheories.Making W B F` relates a **bearer** to a fact, at a world.
`Arena.explains` instead relates facts. `Ontic.Causes` is efficient causation.
They are distinct. `InstanceMaker` can project a reason through an individual's
existence fact; its soundness is proved only with existing factivity and
coherence. It is not the definition of every truthmaker. `lawGround` has a
uniform fact-reason but no world-immanent uniform bearer maker.

Sound making requires both truth of the made fact and existence of that maker
at the making world. No transitivity, asymmetry or well-foundedness is assumed;
the different argument sorts would first require a typed composition operation.
An individual making a fact of its existence true is an orientation example.
A false fact cannot have a sound maker; an absent candidate fails immanence;
a true negative may lack a maker. Real-world making, aboutness and relevance
need a source-backed analysis or explicit further framework commitments. A
necessary condition is not a sufficient metaphysical analysis.

| Profile | Checked commitment | What it leaves open |
| --- | --- | --- |
| Maximalist | Sound makers for every true fact in the supplied carrier, at every world | Same-maker identity across worlds, production, aboutness |
| Restricted | Sound makers for true facts in a named scope | Makers outside that scope are permitted, not denied |
| Free | Soundness only; no coverage requirement | Both empty and nonempty maker relations are admitted |

The finite `DFact` models are **fragment** models. The stronger
`TRUTHMAKER-TRUTHSET-NONUNIFORMITY` uses **every** `Bool → Prop` truth set as a
truthbearer, ordinary evaluation at each world, and explicit negation and
conjunction closure. On the literal alternating ontology from #938, each true
proposition has a world-immanent maker, and its maker necessitates that truth
wherever that maker exists. Nevertheless, the constant true proposition has
only local makers, with no uniform maker and no necessary individual. This
removes the positive-only fragment loophole within that full propositional
truth-set interpretation. It does not model all essential/aboutness theses of
Armstrong, Merricks or another metaphysical theory, and it does not prove the
ontology metaphysically possible.

### Exact consequences and controls

- Maximalist implies each restricted policy and free semantics. The implication
  is scope inclusion; it is not three mutually exclusive or exhaustive
  worldviews. Free semantics is deliberately permissive.
- Coverage of a necessary fact gives local makers. Maker necessitation does
  not turn these varying bearers into one necessary maker.
- A uniform maker, world immanence and actual self-access give that SAME
  bearer's actual and accessible-world existence. Factivity and existence-fact
  coherence are unnecessary for this direct bearer theorem; the relation
  already has an individual argument. This is conditional, not a defense of
  uniformity or immanence.
- The finite `fixedBearer` interpretation has both maximalist coverage and a
  uniform maker, so the positive branch is satisfiable. It causes nothing.
  `switchingFixedMaking` retains a necessary individual and maximalist coverage
  but switches makers of the existential fact: necessary individual existence
  alone does not ensure it makes that fact true everywhere.
- The restricted relation has a positive, actual existence-fact maker and a
  true unmade existential fact. `TRUTHMAKER-RESTRICTED-SEPARATION` proves
  explicit noncoverage and failure of maximalism. The original frozen
  `TheoryMap` has a weaker existential-negation conjunct at this point;
  rather than edit that target after freezing, the strong intended claim is
  separately frozen and certified in this companion result. No proof of the
  weaker conjunct is advertised as the strong separation.
- Free semantics has both a no-maker interpretation and the nonempty local
  interpretation. It is not a universal denial of making.

### Negative truth and the eligible-maker domain

The #554-style core is now checked under the SAME new making vocabulary:

1. `EmptyFact A e` makes truth of e equivalent to absence of **every eligible
   roster member**.
2. That true negative fact requires some maker there (`NeedsMakerAt`).
3. A maker exists in its making world (`WorldImmanent`).

These are inconsistent; no S5, causation or contingency premise is used. The
coverage instance for this one negative fact suffices; unrestricted maximalism
is stronger than needed. Each omission has a typed control: populated world
without an empty truth; empty world without required coverage; or factive
making by a non-immanent candidate. The third is an omission model, not an
endorsed ontology of nonexistent entities.

`negativeArena` represents an actual positive existence truth and an accessible
true negative, with substantive existence-only coverage. It has no maker for
the negative, and maximalism fails. This comparison is relative to the stated
scope, not a refutation of every restricted theory.

B empties **all eligible makers**, including abstracts if those belong to B.
That B exhausts reality is itself an OPEN domain-completeness bridge. A separate
`abstractArena` is concretely empty according to a supplied false concrete
predicate but has an existing maker. The negative label there means concrete
absence (`ConcreteEmptyFact`), not absolute absence. Maximalism and immanence
survive; only the added `ConcreteMaker` bridge excludes that interpretation.
No independent analysis of concreteness or justification of empty-world
possibility is supplied. This advances #554's formal core but does not close
that whole issue or add a self-reference/diagonal assumption.

### Actual premise comparison

All four certificates are source-free logical/model results, reusing the exact
prior `truthmakers_facts`, `lawGround_facts` and `fixedBearer_facts` theorems.
No truthmaker scope, necessity, empty-world possibility, source commitment or
root premise is independently established. The necessary-being route would
still need uniformity (or a separate principle supplying it) and its semantic
applicability. The PR reports computed `frontier-diff`; no hand-counted premise
reduction is inferred from the new relation's bearer argument.

## Exact empty-world core and distinct replies (#554)

The follow-up `EMPTY-TRUTHMAKER-ETI-INCOMPATIBLE` registers the exact three
open commitments in `CONFIG-EMPTY-TRUTHMAKER-ETI`, rather than treating the
premise-free `NegativeMap` certificate as if it registered them:

- E: some world accessible from the root contains no existent in the eligible
  roster, including abstracts if eligible.
- T: at every accessible world, that single true negative needs a maker.
- I: every such maker exists in its making world.

`Empty` defines the negative as roster absence. `arena` embeds that one fact
into the existing arena; `scopedMaking` restricts making to the root component.
The proof **consumes** `negativeMap.1`, without re-proving its inference. This
adapter makes no claim that its sole fact is a coherent existence label for
every candidate. No coherence premise is used. Factivity is separately recorded
and retained by all three Unit-world/Unit-candidate pullbacks of the existing
negativeArena controls. They violate E, T and I respectively. The live
configuration command checks the exact theorem applications, carrier
enumerations, model evaluations and generated composition, and recognizes the
core as inclusion-minimal. This is not a minimum-cardinality claim over other
languages or an exhaustive partition of metaphysical theories.

`EMPTY-TRUTHMAKER-CONCRETE-INCOMPATIBLE` supplies the previously missing
general bridge. Its exact premises are `ConcreteEmptyAt A C w f` (both
`ConcreteEmptyFact A C f` and truth at w), `NeedsMakerAt A M w f`, and
`ConcreteMaker M C`. The coverage witness belongs to C by ConcreteMaker, while
truth and the concrete-negative interpretation exclude every C member. C is a
supplied predicate: to read it as concrete **existents**, its interpretation
must include existence. This interpretation is explicit, not independently
defended. The abstract control from #1027 remains valid without that bridge.

### Reply profiles and the policies they retain

`EMPTY-TRUTHMAKER-REPLIES` checks five source-free finite fragments. These are
conditional interpretations, not attributions to historical authors or complete
truthmaker theories. `replyArena` has two universally accessible worlds; a
concrete object exists at false, and concrete absence is true only at true.
Rigid candidate identity, concrete extension and fact truth are shared.

| Reply | Explicit eligibility/content | Negative coverage at true | Immanence | Maker necessitation |
| --- | --- | --- | --- | --- |
| Abstract object | Existing nonconcrete object at both worlds; primitive making of the contingent negative | yes | yes | **fails**: that same object also exists where the negative is false |
| Absence fact | Reified absence token exists exactly where concrete absence obtains; its content is that negative | yes | yes | yes |
| Totality fact | Separate rigid empty/singleton inventory tokens; eligibility exactly matches the whole concrete inventory; only the empty inventory token makes the negative | yes | yes | yes |
| External maker | Candidate exists at the other accessible world false, is absent at true, and is stipulated to make the negative at true | yes | **fails** | **fails** in this profile |
| Necessary-proposition maker | Separate wholly concrete-empty profile; reified proposition candidate exists everywhere, the negative itself is necessary, making is additionally stipulated | yes, at every world | yes | yes |

Every row fails ConcreteMaker and preserves truth factivity. The absence and
totality rows are stronger surviving fragment replies than a generic
unconstrained nonconcrete flag: the first fixes negative content/eligibility;
the second encodes complete rigid inventories with a nonempty comparison world.
Their tokens are entities only by an explicit reification policy. No true
proposition is silently promoted to an existent token. The external row improves
on the original outsideMaking omission: its candidate really exists elsewhere,
but that fact does not turn it into an immanent maker at the target or explain
external grounding. Worlds need not be physical locations, and this existence
elsewhere is not an endorsement of a particular ontology.

The necessary-proposition row changes scope explicitly. A necessary truth's
content cannot entail the **contingent** negative in replyArena: it would have
to hold at false as well. In the wholly concrete-empty profile the negative is
itself necessary, so a reified-proposition policy with making can supply it.
The same necessary truth with `noMaking` fails coverage. Thus bare necessary
truth does not supply a maker, and necessary truth, necessary candidate
existence and a truthmaking relation are three different commitments. This
connects directly to [#466](https://github.com/moritzbrantner/truth-core/issues/466).
The row does not establish necessary being in reality. In particular, population
at each accessible world never licenses a fixed necessary bearer by itself.

### Boundaries, rejected shortcuts and remaining burdens

Rejected shortcuts: register the closed NegativeMap as the three open premises;
replace concrete emptiness with absolute absence; treat an inhabited outer
carrier as population; call outsideMaking an existing external ontology;
identify a tautology with an eligible maker; let one rigid totality token change
its inventory; or require maker necessitation without checking it on the
abstract/external rows. The new profiles expose rather than hide these costs.

Concrete examples are formal inventory fragments, not observations of real
metaphysical grounding. Source attribution, real-world applicability, adequacy
and relevance of primitive making, abstract/proposition/fact reification,
eligible-domain completeness, empty-world possibility, maximalism and the
concrete-maker bridge remain **OPEN**. No causal interpretation, S5,
self-reference axiom, or new dependency is introduced. No claim is made that
these fragments exhaust all historical absence/totality theories. Their
substantive minimal distinctions and policy costs are what is certified.
The optional Milne branch remains outside this batch.

Actual premise comparison: no root premise is discharged, moved or defended.
`frontier-diff` against b37d1923 reports 90 open premises before/after, cheapest
route 31 before/after and no route changes. The incompatible core constrains
joint acceptance of E/T/I; it selects no preferred rejection. Abstract, absence,
totality and reified-proposition replies remain live against concrete emptiness
without ConcreteMaker; the external reply additionally rejects local immanence.

## Matched makers and the adapter to a necessary concretum (selected integration)

The selected integration of #485 asks which truthmaker commitments supply a
uniform ground and which supply an actual necessary concrete bearer. Two results
answer it. Both are in `TruthCore.Explanation.MatchedMakers` and
`TruthCore.Results.Explanation.MatchedMakers.Solution`, reuse the `Making`
vocabulary of #941 unchanged, and are analyst formulations with attribution
deferred. No source was read for them. The independent challenge is
[pr-2497](../reviews/pr-2497.md).

### The adapter

`necessaryConcrete` (argument `682e8441`) concludes
`NecessaryConcreteAt` (`b19ffd92`) for the profile read off an arena, from four
premises:

| premise | statement | what it adds |
| --- | --- | --- |
| world immanence | `307185eb` | a maker exists where it makes |
| concrete-maker policy | `c3e23569` | every maker of every fact is concrete (applied with the constant extension of the profile's rigid concreteness) |
| self-access of the selected world | `2b20b5af` (`ActualReflexive`) | the selected world is among the accessible ones |
| uniform maker | `ff00e74f` | one bearer makes the fact at every accessible world |

The witness is the uniform maker itself. The concrete-maker policy is global, but
the proof uses it only for the uniform maker, so that premise is stronger than
needed. The profile's grounding relation is arbitrary, so the consumers of
`NecessaryConcreteAt` keep all their own premises. For example, the coverage
route to `NecessaryConcreteUnderivedAt` (`36c6b111`) still needs well-founded
actual grounding, no contingent concrete support, coverage and its logic premise.
This is the exact, adopted adapter that the selected integration asked for.

### What each account puts behind the necessity

`MatchedMap` (argument `8990ac09`) fixes one interpretation, `full`: two worlds
that see each other, concreta `a` (world false only), `b` (world true only) and
`g` (both), a candidate `law` (both) that is not concrete, and the fact `some`,
true where a concrete candidate exists. Three making relations of `some` are
compared in it.

| account | maker | sound, covers `some`, necessitates | uniform | maker necessary | concrete maker |
| --- | --- | --- | --- | --- | --- |
| local | `a` at false, `b` at true | yes | no | no | yes |
| uniform law | `law` everywhere | yes | yes | yes | no |
| uniform concrete | `g` everywhere | yes | yes | yes | yes |

In `full`, `g` exists at every world whatever making relation is chosen, so the
profile meets `NecessaryConcreteAt` under all three accounts. The comparison in
`full` is between making relations, not ontologies. `pruned` is where the local
and law accounts are tested without `g`.

**The law here is a bearer.** It is a candidate of the roster that exists at every
world. It is not the law-fact of `DisjunctionGround.lawGround`, which is a reason
among facts. A law-fact is a fact, not a bearer, so it is no maker in a `Making`
relation; in `lawGround` no world-immanent making relation has a uniform maker at
all (`TheoryMap`, last clause). On that reading the rival is not a uniform-maker
account, and the concrete-maker policy does not bear on it. The bearer reading uses `Ontic.ExistsAt` for a candidate
that is not concrete. The root route's calibration `2d9807a5`, with the
existence-in-act contract, reads existence at a world as existence in re, so that
nothing non-concrete exists there. The bearer-law rival therefore rejects that
calibration.

Two general results say where each account puts the necessity of the fact:

1. **Maker at each world.** Given truth soundness and coverage of the fact, a
   maker at every accessible world is equivalent to the fact's necessity. This
   holds for all three relations. The local account has nothing beyond it, so it
   restates the necessity as "some maker at each world".
2. **Uniform.** One actual making fact, maker necessitation and the maker's
   necessary existence give the fact's necessity. A uniform account exchanges the
   necessity of the de dicto fact for one bearer's necessary existence. The law
   and the concrete account both leave that existence unexplained.

Each account's premises include a claim about every accessible world: a maker at
each world, or one maker existing at each. None derives the fact's necessity from
premises about the selected world alone. Both results follow by unfolding the
definitions and are no discovery. Their use is that they state each account's
load in one vocabulary.

Encoding artifacts to keep in view:
- In every model the arena's `explains` relation is empty and there is no
  causation, so the comparison is about making only.
- Maker necessitation holds in each model because `some` is true at every world
  there, so it does not discriminate between the accounts here.
- Candidates and concreteness are rigid by construction.

`pruned` deletes `g`. The local and law accounts keep soundness, coverage,
necessitation and the necessity of `some`, and no profile has a necessary
concretum, so the conditions of neither account entail one. Four omission
interpretations show that no one of the four adapter premises can be dropped,
given the other three, in these finite interpretations:

- `alternatingMaking` in `pruned`: no uniform maker;
- `lawMaking` in `pruned`: no concrete maker;
- `concreteMaking` in `pruned`: not immanent, since `g` is absent;
- `alternatingMaking` in `unseen`: world false does not access itself.

`concreteMaking` in `full` satisfies all four premises. The controls do not show
that a premise cannot be weakened.

### Reuse

Parts 1 and 2 and the models restate existing results in one vocabulary:

- The adapter is `TheoryMap` part 3 with concreteness added and with the `Profile`
  conclusion type. That part's existential conclusion drops the maker identity
  that the concrete-maker policy needs, so the three-line step is reproved here.
- The backward half of part 1 is `TheoryMap` part 4, there under `Maximalist`. The
  forward half is the making analogue of `DisjunctionGroundMap` part 2.
- Part 2 is the making analogue of the necessary-being horn of the fork in
  `DisjunctionGroundMap` part 5.
- `alternatingMaking` in `full` (a necessary individual beside a maker that is not
  uniform) repeats `fixedBearer` with `switchingFixedMaking`.
- `TheoryMap`'s last clause already compares `lawGround` with bearer making.

### Positive and rival assessment

| | local | uniform law | uniform concrete |
| --- | --- | --- | --- |
| primitive necessity | de dicto population (the fact at every world) | a bearer that is not concrete exists at every world | a concretum exists at every world |
| still to supply on its own terms | nothing further | how a bearer that is not concrete makes a concrete-existence fact true | nothing further |
| owed under a necessity-PSR (#312) | why every world has some concretum | why the law exists at every world | why the concretum exists at every world |
| compatible with the root calibration 2d9807a5 | yes | no (a non-concrete existent) | yes |
| yields `b19ffd92` | no (`pruned`) | no (`pruned`) | yes (adapter) |

- **What the uniform accounts add.** Both name one item that makes the fact true
  at every world. The local account names none. Part 1 holds for all three
  accounts, so it is uniformity, not part 1, that differs. By part 2 a uniform
  account exchanges the primitive necessity of the de dicto fact for the primitive
  necessary existence of one bearer, together with maker necessitation. In these
  models maker necessitation holds only because the fact is true everywhere.
  Neither primitive is explained here. Under a necessity-PSR (#312) the bearer's
  necessary existence is itself a necessary fact owing a reason, unless a further
  premise such as self-explanation is supplied, and none is stated. On the
  criterion "leaves a necessity unexplained" the three accounts are at parity in
  this slice. They differ in which necessity is primitive, and only the concrete
  account's is the conclusion the root route consumes.
- **Strongest rival: the law account.** On the reading modelled here, it has the
  structure of the concrete account (part 2) without a concrete bearer. Of the
  adapter's four premises it fails only the concrete-maker policy `c3e23569`,
  which is global over all makers and facts. That policy suffices to exclude it,
  but it is not the only premise that does. The root calibration `2d9807a5` with
  the existence-in-act contract excludes a non-concrete existent. On the law-fact
  reading, the instance reading `InstanceGrounding` excludes it in the fork. The
  empty-world work above also used the concrete-maker policy
  (`EMPTY-TRUTHMAKER-CONCRETE-INCOMPATIBLE`). Its warrant is open.
- **The local account** (a rival of the kind associated with Oppy; no passage was
  read) survives every model. It takes the necessity of the existential fact as
  given, just as the uniform accounts take a bearer's necessary existence as
  given. Under a necessity-PSR each owes a reason; without one, neither is a cost.

### Next discriminating test

Two open premises do separate work. Separate them.

(a) Does a necessary fact need a uniform maker, or is a maker at each world
enough? This is the necessity-PSR question of #312, asked of truthmaking. It
decides between the local account and both uniform ones. It must also say
whether the bearer's necessary existence then owes a reason.

(b) Can a maker that is not concrete make a concrete-existence fact true? Two
candidates already in the corpus answer no: the instance reading
`InstanceGrounding` (`DisjunctionGround`) and the root calibration `2d9807a5`.
Try stating the concrete-maker policy for concrete-existence facts only. Compare
it with these two, and test whether the law account must give its law a relation
to concreta that is production or grounding. If it must, the policy reduces to
the existing distinction between truthmaking and production (`ec276045`).

Neither test is attempted in this slice.

Root frontier: this PR adds a derivation under `NecessaryConcreteAt`. Its four
premises are open; the computed `frontier-diff` is in the PR. No premise is
established.

## Research attempts citing this note

- [Dedicated bearer MakesTrue semantics retains PSR arena literally and distinguishes…](../../corpus/attempts/truthmaker-theories-941.json)
- [Reused exact negativeMap pointwise proof and already-certified negativeArena omission controls…](../../corpus/attempts/empty-truthmaker-554.json)
