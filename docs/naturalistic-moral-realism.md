# Objective naturalistic moral realism and Catholic natural law

Issue #249 compares **two substantial primary-source proposals**, not naturalism
as a synonym for emotivism, error theory, relativism or evolutionary debunking.
It extends the question set and V/S/U/C vocabulary of
[the metaethics comparison](../TruthCore/Comparison/Metaethics.lean) and the
availability/content distinction in [AnswerMap](../TruthCore/Metaethics/AnswerMap.lean).
There is no aggregate score, and a sourced answer counts as an answer even when
its defense is open. The same rule applies to Catholic answers. [Original PR #271](https://github.com/moritzbrantner/formal-logos/pull/271)

## Primary witnesses and strongest versions

Both complete primary arguments are byte-pinned `web_snapshot` witnesses and
were materialized before these readings. Copyrighted PDFs and extracted text
are not committed. The physical PDF selectors exclude cover pages; citations
below use printed pagination. Railton is the original journal article;
Boyd is the *Contemporary Materialism* reprint with its own pagination, not
silently the original *Essays on Moral Realism* pages.

* **Railton:** *Moral Realism* (1986), pp.163–207,
  [UNAM primary reading copy](https://www.filosoficas.unam.mx/docs/1110/files/Railton%20Moral%20realism.pdf),
  passage `RAILTON-MORAL-REALISM-FULL`.
  His reforming naturalism identifies non-moral welfare with satisfaction of
  objective interests (§III), then proposes a distinct impartial criterion
  of moral rightness (§IV). Full information concerns what an idealized person
  would want **the actual person** to seek, not what the idealized person wants
  for their own life. The natural reduction basis explains the idealized
  response; that response does not create welfare (pp.175–176). Interpersonal
  comparison and equal consideration are substantive commitments, not a
  deduction from biology, current desire, pleasure or survival alone.
* **Boyd:** *How to be a Moral Realist*, reprint §§1–5, pp.307–352,
  [author-uploaded primary reading copy, mirrored](https://r.jordan.im/download/philosophy/Boyd%20-%20How%20to%20be%20a%20Moral%20Realist.pdf),
  passage `BOYD-HOW-TO-BE-A-MORAL-REALIST-FULL`.
  His Cornell-style proposal defines moral goodness by homeostatically
  clustered human goods and sustaining mechanisms (§4.3), with causal reference
  and empirical moral inquiry (§§3.6–3.8,4.4–4.5). It permits indeterminate
  borderline cases; it does not promise an analytic definition in physics
  vocabulary. Goods include psychological and social needs alongside bodily
  needs. Whether the cluster exists and regulates reference sufficiently is a
  substantive empirical and philosophical hypothesis.

Catholic natural law reuses the existing `CatholicNaturalLaw` bundle and its
consistency result, rather than creating another Catholic model. Its practical
good, ontological actuality and privation must remain distinguished. Likewise,
Railton's welfare, his impartial rightness and Boyd's positive moral goodness
are three roles, not three names for an already identified proposition
(`DISAMB-NATURALISTIC-EVALUATIVE-ROLES`). These selected systems are complete
comparison accounts over these questions **to the extent recorded**, not
exhaustive reconstructions of either author's worldview.

## Shared answer map

**V** means the indicated *scoped* answer has a formal result; **S** a sourced
answer whose defense is open; **U** no answer to that question in the recorded
account; **C** a contradiction of the stated shared datum. A cell is **S** only
when a recorded claim's own statement gives the account's answer to that question.
An answer inferred by the analyst from a claim about something else (for example
from truth-aptness alone) is **U** until a sourced claim or a verified result
supplies it (owner decision of 2026-10-26 on #390, item 3; #1558). Each such
downgrade below names what would re-upgrade it. In particular,
consistency with moral error answers **can error occur?**, not **has error
actually occurred?** Neither consistency nor a proposed definition establishes
successful objective grounding in reality.

The existing eight metaethical questions are retained, including disagreement
and the evil premise. Mind-independence and epistemology are added for all
three systems. Each cell identifies its answer rather than reporting mere
availability.

| Shared question | Railton | Boyd | Catholic natural law |
|---|---|---|---|
| Q-MORAL-GROUNDING: what makes the evaluative judgment true; what is the explanatory order? | **S:** natural relational/dispositional facts ground objective interests; impartial rationality over those interests assesses rightness (pp.175–176,190–191). Ideal response tracks the basis. | **S:** human goods and their causal homeostasis, not approval alone, define goodness and regulate its recognition (§§4.3,4.5). | **S:** actuality for ontological good and privation of a *due* good for evil (ST I q.5 a.1, q.48 a.3). The bridge to each practical judgment remains substantive. |
| Q-MORAL-LANGUAGE-VALIDITY: why does moral modus ponens preserve truth? | **S:** descriptive propositions are the proposed account. `NATURAL-PREDICATE-MODUS-PONENS` verifies its logical part under an adopted shared semantics; the full semantic bridge is open. | **S:** descriptive positive-goodness propositions; the same logical result applies conditionally, with the same open semantic bridge. | **U** (was S; #1558): the only claim is truth-aptness (q.94 a.4), and truth-aptness alone supplies no compositional semantics (below). Re-upgrade: a sourced claim that the account gives moral sentences propositional, compositional truth conditions. |
| Q-MORAL-ERROR: can an appraiser be mistaken? | **V, possibility:** the fragment admits a false, truth-apt moral belief alongside a true ascription (`NATURALIST-RAILTON-ASCRIPTION-CONSISTENT`). Fallible learning and mistaken moralities are explicit, pp.165,193–195. | **V, possibility:** the positive-case fragment admits cognitive error (`NATURALIST-BOYD-ASCRIPTION-CONSISTENT`); §§1.1,4.4,4.6. | **V:** the existing Germans result supplies an attributed instance (`AQUINAS-ST-I-II-Q94-A4-GERMANS-ERRED`). |
| Q-MORAL-DISAGREEMENT: can contrary judgments conflict in belief? | **U** (was S; #1558): no recorded Railton claim states an answer to the disagreement question; the cell inferred one from his cognitivism and the pp.193–195 learning claim. Re-upgrade: a claim on a passage where Railton treats moral disagreement. | **S:** yes, divergent conceptions may concern a shared referent (§§4.5–4.6); hard cases can also be genuinely indeterminate. | **U** (was S; #1558): inferred from truth-aptness (q.94 a.4), not stated. Re-upgrade: a sourced claim, or the one-step derivation from `STMT-MORAL-JUDGMENTS-ARE-TRUTH-APT` to genuine contradiction (audit #390 section 6 candidate). |
| Q-MORAL-PROGRESS: can revision correct a view? | **S:** feedback from excluded interests can correct norms; reversals and persistent domination remain possible (pp.193–195). | **S:** improved understanding of human goods and social experiments can correct judgments (§§4.3–4.4). No guarantee of convergence. | **S:** corruption of natural-law judgment needs correction (q.94 a.5 ad 1); this is not a theorem of inevitable historical progress. |
| Q-ROBUST-TRUTH: is truth more than minimal acceptance? | **S:** non-epistemic truth and objective relational properties (p.165); the proposed truthmaking account is not proved adequate. | **S:** real properties and truth substantially independent of moral opinions (§1.1); no universal bivalence over vague cases is asserted. | **U** (was S; #1558): the q.94 a.4 claim states truth-aptness (practical truth or rectitude, the same for all as to common principles), not that this truth is more than minimal. Re-upgrade: a sourced claim reading Aquinas's practical truth as robust. |
| Q-NORMATIVE-REASONS: why pursue the good? | **S:** instrumental reasons from actual/objective interests, and justification from an impartial standpoint; not every rational agent has an end-independent instrumental reason (pp.201–204). | **S:** human needs and sympathy contingently join moral cognition and reasons in normal humans (§4.7); informed indifference is logically possible. | **S:** the first practical precept says pursue good and avoid evil, in the order of natural inclinations (q.94 a.2). Its self-evidence/defense is an existing open candidate. |
| Q-EVIL-PREMISE: is the problem of evil's existential sentence true? | **U:** this thin bundle does not assert an actual instance satisfying that separately identified sentence. A criterion for wrongness is not an existential premise. | **U:** similarly no actual evil-premise instance is derived. | **U:** similarly absent from `CatholicNaturalLaw`; the separately sourced problem-of-evil bundle proves it with additional premises. |
| Q-MIND-INDEPENDENCE: independent of appraisers' moral beliefs? | **S:** yes; dependence on actual human constitution, needs and circumstances is not dependence on mere moral opinion (pp.165,182–183). | **S:** largely independent of opinions/theories, not independent of all psychological and social facts (§1.1). | **U** (was S; #1558): "the same for all" is universality of the common principles, not independence from appraisers' beliefs. Re-upgrade: a sourced claim on appraiser independence. |
| Q-MORAL-EPISTEMOLOGY: how can we know? | **S:** fallible experiential feedback and historically constrained inquiry (pp.193–195, claim RAILTON-193-FALLIBLE-LEARNING). The earlier citations of pp.179–182 and p.171 (external criteria of warrant) have no recorded claim and are withdrawn until one exists (#1558). | **S:** observation, sympathy, trained judgment and reflective equilibrium; adequate prior approximation and causal access are required (§§4.2–4.5). | **S:** first principles through practical reason and natural inclinations, with special conclusions liable to corruption (q.94 aa.2,4). No infallibility claim. |

| Theory | V | S | U | C |
|---|---:|---:|---:|---:|
| Railton, recorded fragment | 1 | 7 | 2 | 0 |
| Boyd, recorded fragment | 1 | 8 | 1 | 0 |
| Catholic natural law, same expanded questions | 1 | 4 | 5 | 0 |

These counts measure the availability and kind of recorded answers, not their
truth, strength or equal philosophical merit. The source-backed propositional response in the Railton and Boyd validity cells
(their descriptive-truth claims) has a verified logical part **only under the
expressly adopted shared compositional semantics**, so those cells stay S rather
than V. The same logical result would apply to Catholic natural law under the
same open bridge, but no recorded claim gives that account a propositional
semantics (only truth-aptness), so its cell is U (#1558; the older #185 record
also counted it unexplained). The error row is the shared question over aptitude
(DEF-TRUTH-VALUE: the kind of sentence that can be true or false, neutral between
robust and minimal truth) for all three columns. The robust and minimal readings are
split in `TruthCore.Comparison.Metaethics` (#1558). There, affirming aptitude entails
neither robust nor minimal aptness, so the Catholic robust-error cell waits on the same
sourced robust reading of q.94 a.4 as Q-ROBUST-TRUTH. The open bridge is
`STMT-DESCRIPTIVE-MORAL-ASCRIPTIONS-HAVE-COMPOSITIONAL-TRUTH-CONDITIONS`,
with a research candidate. Truth-aptness by itself is not a proof that a
historical theory supplies that full semantics. The result is a logical
transcription of implication elimination, closes no ethical frontier premise,
and establishes no natural-language semantic completeness. The same condition
and limitation apply to all three columns.

Naturalism now has a source-backed grounding answer. Leaving its defense open
must not turn its cell into U. Conversely, merely naming an unexplained natural
property, stipulating an iff, constructing a model or rejecting God would not
establish objective grounding. Catholic actuality/privation and the practical
precept face the same distinction between a recorded answer and an established
adequate explanation. The older problem-of-evil naturalist-placeholder comment
is superseded by these records; no theorem of that separate comparison changes.

## Objections, strongest replies and exact formal consequences

**Identity/reduction.** An objector can ask whether the proposed natural property
really preserves the evaluative role. Railton concedes meaningful open questions
and assesses reforming definitions by normative function and empirical success
(pp.204–205). Boyd distinguishes natural/causal from analytic definition and
allows different conceptions to share reference (§§3.6–3.8,4.5). Neither reply is
“the definition proves itself.” `UNRECOGNIZED-PROPERTY-IDENTITY-POSSIBLE` gives a
nonconstant property literally denoted by distinct names without recognition
of their identity. It defeats only the inference from nonrecognition to
nonidentity. Distinct names do not prove nonsynonymy; nonrecognition does not
prove philosophically significant openness; coextension does not by itself
establish property identity. Moore's full objection and the proposals' semantic
adequacy remain open attacks (`STMT-NATURALIST-IDENTITY-ADEQUACY-OPEN`).

**Normativity.** The claim that every moral obligation supplies a normative
reason independently of contingent ends needs a separate argument. Railton's
denial of universal *instrumental* reasons is not by itself a denial of all
such normative reasons, much less of moral obligation. Railton separates moral
obligation from individual instrumental advantage and appeals to impartial
justification and improved social arrangements (pp.201–204). Boyd appeals to
sympathy's joint cognitive and motivational function in normal humans while
allowing informed but indifferent agents (§4.7). Neither confuses moral
cognition with actual desire. Indifference does not logically establish an
absence of normative reasons. The stronger obligation-to-reason bridge is an
open contested claim, not part of the naturalist bundles or a condition silently
built into “objective morality.”

The two strengthened ascription-consistency theorems construct a shared, nonconstant finite
interpretation satisfying each **distinct** bundle, with explicit `Ascribes` witnesses
for a true sentence and a false sentence accepted in cognitive error, and a positive evaluative act without an *instrumental* reason for
an agent. Their frozen Challenges bind the exact types. This establishes
non-entailment of a universal instrumental-reason link **in the encoded
fragments**: `InstrumentalReason` is separate and lacks that bridge. The revised
finite model contains both an agent with and an agent without an instrumental
reason for the positive act. It does not encode pro-tanto or categorical
normative reasons, so neither theorem concludes their existence or absence.
This does not
prove a real informed amoralist exists or that every commitment of either
historical system is consistent. The finite welfare and homeostasis predicates
are stipulated witnesses; no biological or social claim follows from them.
Railton's equal-benefit maximizing realization is an example compatible with
the abstract criterion, not an attribution of a complete scalar utilitarian
calculus to him. Boyd's theorem covers determinate positive goodness and never
imposes bivalence on his vague cases.

**Explanatory order and epistemology.** Railton's reduction basis and Boyd's
causal homeostasis purport to explain judgment, not arise merely from current
approval. Both offer fallible learning accounts; neither requires automatic
convergence or takes every culturally entrenched judgment as evidence of truth.
The existence and adequacy of the proposed natural bases remain philosophical
and empirical obligations. The new candidates preserve those obligations
without relabeling the already sourced accounts unexplained. No result proves
Catholicism or naturalism true, refutes the alternative whole worldview, or
closes an ethical root frontier node. The new relations are `attacks`, not
`refutes`.

## Moral access comparison: evolutionary influence and correlation (#373)

This bounded comparison refines **Q-MORAL-EPISTEMOLOGY**, using the existing
Q-MIND-INDEPENDENCE and Q-MORAL-GROUNDING distinctions. It adds no new question
identity, numeric confidence or aggregate score. The earlier ten-question counts
retain their original scope. A sourced proposed answer is **S**, not a verified
adequacy result; none of the following mechanisms has been shown here to explain
actual moral knowledge. Mere truth-aptness and possible error do not answer access.

### Challenge and scope

Street, *A Darwinian Dilemma* (2006), §§2–7, pp.110–139, presents a conditional
challenge: given extensive evolutionary influence, an attitude-independent realist
owes a truth–selection relation. She argues that no relation yields skepticism,
while truth-tracking loses to an adaptive-link explanation. The evolutionary
picture is expressly speculative (§3), rational reflection is acknowledged
(pp.123–124), and this is **her proposed dilemma**, not a checked exhaustive fork.
Its scientific comparison, skeptical inference and exhaustion of explanations
remain disputed (`STMT-STREET-DARWINIAN-ACCESS-CHALLENGE`).

Her taxonomy also matters: pp.136–137 classify Railton's **individual non-moral
welfare** as anti-realist under stronger attitude-independence. That does not revise
our weaker appraiser-independence statement, refute his account or extend the
classification to his impartial rightness criterion. The existing natural-basis
explanatory order remains intact. `DISAMB-MORAL-ACCESS-TRACKING-AND-INDEPENDENCE`
records this distinction rather than merging meanings by the word “realism.”

### Positive replies under one access question

| Recorded account | Proposed access mechanism and source | Remaining commitments, assessed symmetrically |
|---|---|---|
| Railton's naturalism | Natural facts can affect judgment through causal feedback; inquiry can expose excluded interests and correct arrangements (1986 pp.171–172,193–195; existing `STMT-RAILTON-FALLIBLE-MORAL-LEARNING`). | The proposed natural basis must genuinely occupy the evaluative role; feedback must connect to that basis rather than merely power or conformity. Equal consideration is substantive. Repression and reversals remain possible. |
| Boyd's naturalism | Human goods and their homeostatic mechanisms can regulate inquiry; observation, sympathy and reflective equilibrium are theory-dependent (reprint §§4.4–4.5, especially pp.332–333; existing `STMT-BOYD-EMPIRICAL-MORAL-INQUIRY`). | The goods/homeostasis proposal and causal reference need defense; background beliefs must already be sufficiently approximately true. Calling inquiry empirical supplies no automatic reliability or convergence. |
| Enoch's robust realism | A third factor links selected-for judgment to independently valued survival, with a causal route to belief and a noncausal normative connection. Reasoning from suitable starting points can improve a modest correlation (2010 §§5.1–5.3, pp.427–434; `STMT-ENOCH-THIRD-FACTOR-ACCESS-REPLY`). | Survival's qualified goodness is an independent normative assumption, not true because selected. The belief–action mechanism, adequate starting points and reasoning need support. The proposal allows error and residual epistemic luck; it is not fully counterfactually robust. Note 44 distinguishes explaining correlation/possibly defeating a defeater from directly justifying belief. |
| Catholic natural law, recorded q.94 account | Practical reason apprehends goods in the order of natural inclinations; general principles and particular conclusions differ (I–II q.94 aa.2,4; existing first-precept and correction records). | The teleological interpretation of human goods, access to the relevant inclinations and the reliability of particular application need defense. q.94 a.2 ad2 requires rational regulation of inclinations; not every urge is a moral standard. q.94 a.4 admits passion, custom and corrupted nature can impair judgment. This range does **not** supply an explicit divine-design guarantee, defeat every evolutionary explanation, or prove access merely by naming God. |

Enoch frames the challenge as explaining a specified truth–belief correlation
(§§3.1–3.2, pp.421–423), not supplying a new analysis of knowledge. He grants that
naturalists can in principle offer causal access, depending on details. His own
third-factor response challenges the restriction of acceptable explanations to
causal tracking; whether that response adequately explains the actual correlation
is still open. His normative connection is not a second causal influence.

The Catholic q.94 source supplies a positive teleological account and fallibility,
not a free epistemic advantage. The same distinction between a proposed mechanism
and independently defended sufficiency applies to all four rows. The selected
sources do not establish equal merit, actual reliability or compatibility of every
commitment in each complete worldview. Street's full constructivist alternative,
stronger Catholic design/illumination arguments and other realist replies remain
outside this one comparison slice; they are not silently refuted.

### Consequence, premise comparison and next test

No new theorem was manufactured. `FITNESS-TRUTH-BOUNDARY` (#651) already separates
successful behavior from truth in an explicit binary belief/desire mechanism; its
countermodel provides no frequency, moral-truth encoding, skeptical probability or
exhaustive classification of explanatory replies. A new argument merely assuming
“all adequate explanations causally track” would hide the precise disputed bridge.

This reading narrows two tempting eliminations: “all realist naturalisms face the
same horn” requires a common independence profile, and “only causal tracking can
explain access” requires answering the third-factor reply. Neither universal claim
has been certified. No rival worldview is eliminated by this batch. No existing
root-path open premise is retained under a new name, added or discharged; the route
costs and reaching-root leaf set are unchanged. Sourced commitments remain open.

The next decisive comparison is whether each mechanism explains the same specified
range of judgments, with independently supported starting points and normative
standards, while allowing its documented errors. A stronger counterfactual
reliability demand must be stated and defended symmetrically, not imposed only on
Enoch while exempting naturalism or natural law. This is an explanatory-adequacy
obligation, not a request to infer a moral conclusion from an unconstrained `Prop`.

#1586 quantifies the third-factor row in `docs/notes/third-factor-tracking-1586.md`.
On one case distribution, a selection error of at most e1 and a factor/truth gap
of at most e2 bound agreement below by 1 − e1 − e2, with no independence assumed.
For binary verdicts and a finite measure, the bound taken at the actual error
rates is attained exactly when the two errors almost surely never fall on the
same case (null overlap). An aggregate gap bounds a subclass only after dividing
by the subclass weight.

Survival's pro tanto goodness does not bound e2 for all-things-considered or
impartial verdicts. Nor does it bound the reverse direction of the pro tanto gap
(acts with a reason the factor does not favour). It bears at most on the one-way
part, which gives a certified one-sided bound on wrongly endorsed acts. The
two-sided correlation needs a further open bound. On impartial conflict cases,
accuracy rests on Enoch's reasoning step, a further reliability premise whose
inputs the third factor shapes and which e1 and e2 do not bound. All rates
remain open.

### Witness and interpretation boundary

New primary passages: `STREET-DARWINIAN-DILEMMA-FULL` (SJSU university-hosted
teaching copy of the published paper, 58 physical pages with original journal
pagination) and `ENOCH-METANORMATIVE-EPISTEMOLOGICAL-CHALLENGE-FULL`
(instructor-hosted teaching PDF, 26 physical pages). Both were byte-pinned,
materialized and read in the cited argument ranges with surrounding context.
Only hashes, locators and paraphrases are committed; copyright stays with the
rights holders. These live teaching URLs have no pinned archive fallback in this
batch, so availability remains a limitation. Enoch's official author publication
page was only a bibliographic pointer, not the paper witness. No secondary snippet
was used as claim evidence. The full papers are pinned, but only the cited coherent
argument ranges were processed; neither author is declared exhausted.

The first delivered revision ae347c1c used the Pittsburgh two-up Street PDF
(`https://sites.pitt.edu/~mthompso/readings/street.pdf`, 17,043,293 bytes,
raw SHA-256 `e7edd6b8083b92fec9a7b2798abf50a2ffcd395d9a00cb91e9031ac5e1d45123`).
Its source bytes did not drift. Local Poppler 26.01.0 extracted normalized text
`9add9397d0b2172cf056f531c07e0f202ba40776b2b5fb2e2403f6a1a6592671`, while
[CI40760201489](https://github.com/moritzbrantner/truth-core/actions/runs/40760201489)
failed that integrity boundary with
`93cbc304e6a3374e3ed4c1d01d58a1e1a4c4c1c26abbe046bf650a42e4b41e90`.
The run used Ubuntu24.04 image20261025.353 and poppler-utils24.02.0-1ubuntu9.11.
The two-up layout already required per-half-page reading-order checks. Rather
than bless whichever hash CI happened to produce or relax extraction integrity,
the same passage identity was upgraded to a clearer published one-up witness:
SJSU PDF raw SHA-256
`5925edb3e477b366aa3bd85cf76349ca4f7ccb5d1edfb1421d4e86cd88e7fd72`
(322,971 bytes), normalized text
`c49006795cec59425a1fb9894563acb6cff91eb8068ce85e07b7698c6ae10359`.
Both local Poppler26.01.0 and a bounded Ubuntu:noble Poppler24.02.0 comparison
extracted **identical** normalized text from these same replacement bytes.
The replacement was materialized and its cited taxonomy/dilemma passages and
context reread; journal locators and source interpretations did not change.
No extractor, verifier, CI gate or philosophical assumption changed. The original
failure remains evidence of an extractor-sensitive layout, not source-byte drift.

The new statements/claims are prose source readings with **no Lean declaration or
new result**. Their cited source support and the interpretation judgments remain
separate from proof verification. Stronger conclusions about actual truth-tracking,
realism's defeat, naturalism's defeat, or Catholicism do not follow. The substantive
attempt and rejected formalization are recorded in
[`ATTEMPT-MORAL-ACCESS-EVOLUTIONARY-COMPARISON`](../corpus/attempts/moral-access-evolutionary-comparison.json).

## Reproducibility and fidelity sweep

Convention stack resolved at
`c104800c7aaeaea12d56f9093e71bdef6a2ce6fa` (live policy, not a consumer pin).
Materialization used Poppler `pdftotext` 26.01.0 with
`pdftotext -f FIRST -l LAST -enc UTF-8 - -`, a finite subprocess timeout,
physical-page count verification and whitespace normalization. Raw PDF SHA-256
is checked before extraction; the normalized text hash then detects extraction
drift. CI installs `poppler-utils` rather than requiring that local version.

Self-sweep: each attributed statement stays within its verified primary range;
proposals remain proposals. Welfare/rightness/positive goodness/practical good
and categorical/contingent reasons have explicit definitions and disambiguation.
The shared descriptive ascription reading does not strengthen either author
into a full compositional semantics. No universal bivalence, automatic moral
progress, normative necessity, actual empirical grounding or God-dependent
premise was added. Challenges were frozen before Solutions, and every new
formal result has its own argument, inference and Comparator configuration.

The original frozen `NATURALIST-RAILTON-CONSISTENT` and
`NATURALIST-BOYD-CONSISTENT` Challenges are preserved as the weaker
sentence/error claims. Their `TrueMoralAscriptionOccurs` declaration has a
historical name: its type requires only a true moral sentence. It does not
supply an `Ascribes` witness; neither does `ErrorOccurs`. Their corrected prose
therefore promises only true/false moral sentences. The separate
`NATURALIST-RAILTON-ASCRIPTION-CONSISTENT` and
`NATURALIST-BOYD-ASCRIPTION-CONSISTENT` identities freeze the stronger types.
`AscribedErrorOccurs` ties the erroneous belief to an act through `Ascribes`,
and `TrueEvaluativeAscriptionOccurs` does the same for the true sentence.
Thus replacing `Ascribes` by an empty relation cannot satisfy these stronger
conclusions. The source-reading commitments are unchanged; shared model-fact
lemmas are reused by both generations of results.

## Identical-evidence test (#703)

The concrete question is whether **deliberately killing an innocent person in the
case under consideration is prohibited**. This is a question about prohibition,
not whether an indifferent agent happens to care, whether a belief is justified,
or whether failure to prove prohibition licenses killing. In particular the
formal negative bit does **not** mean permission: the fixture supplies no
permission predicate or inference. The case-specific objective norm and its
categorical authority remain obligations in #699/#563.

`MORAL-ACCESS-FIBER-CONTROLS` imports and applies
`TruthCore.Results.Logic.CorrectionCriterion.characterization` (#647). It does not
reprove the generic criterion. A state has a conscience/consensus report bit, a
proposed relevant-basis assessment bit and a supplied prohibition bit. Outward
data comprise that report, abstaining behavior and apparent successful
deliberation (the last two are uniformly positive). The basis bit is **omitted**
from outward data; enriched data include it. It is an assessment's proposed
output, not a measurement already proved to track normative truth. This is a
small stress test, not a new metaethical framework or a modal-world ontology.

### Checked controls and their actual scope

| Explicit class | Checked result | Philosophical boundary |
|---|---|---|
| Unrestricted assignments | Two states with report=true, basis=false and opposite prohibition have identical outward data. No exact outward-data classifier exists. | Refutes an exact classifier **on this unrestricted class**. It does not establish that both states are metaphysically admissible under any particular moral account. |
| `NaturalBasis`: prohibition=basis | States with report=true and both bits false versus both bits true remain indistinguishable outwardly. Enriched data do admit an exact classifier. | A naturalist may identify moral truth with a sufficiently rich natural basis. This exposes a constitutive bridge and the need to know its basis; it does not prove that ordinary reports contain that basis. The Boolean equality is an analyst's exact idealization, not an attributed thesis that Boyd/Railton promise perfect observation. |
| `Categorical`: prohibition=true | Even outward data admit an exact classifier (always affirm prohibition). There is also a state with a false report and true prohibition. | An account defending this categorical prohibition excludes the negative assignment. The constant classifier uses the **supplied norm restriction**, not evidence for that norm; its existence establishes no observer's warrant. A Catholic natural-law defense is not refuted by the unrestricted negative assignment. |
| `SufficientBasis`: basis=true implies prohibition | A positive basis is sufficient on this class, but two basis=false states with opposite prohibition share even enriched data. No exact enriched-data classifier exists. | A noncausal normative connection is logically enough for a one-way certificate; exact classification requires more. This is an analyst's sufficient-condition control, **not** Enoch's modest correlation turned into an exceptionless bridge, nor an attribution of this particular prohibition to him. |

The two positive rival responses are therefore explicit and different: a
constitutive natural-basis constraint blocks the *same-basis* opposite-truth pair,
while a categorical norm blocks the negative assignment altogether. The
sufficient-condition control additionally shows why a limited positive warrant
could coexist with failure of a complete classifier. None of these fixtures is a
certificate of the full consistency or actual truth of a named worldview. The
same background meanings and fixed question are retained across the tests;
changing the allowed assignments is visible in the subtype, not hidden in a
new definition of knowledge.

### Strongest sourced access accounts against that pair

These comparisons reuse the existing claims, definitions and disambiguations
from the preceding section; no new attributed claim or source kind is introduced.
The primary witnesses were materialized again and read in the coherent ranges
below before this application. The cited q.94 passages concern practical reason
and human inclinations, not an independent complete derivation of the specified
innocent-killing prohibition.

| Account and exact existing reading | Is the thin opposite-truth pair admissible on its strongest premises? | Additional bridge still to defend for this question |
|---|---|---|
| Catholic natural law: ST I–II q.94 a.2 co./ad2; a.4 co./ad3, `STMT-FIRST-PRECEPT-OF-NATURAL-LAW` and the existing correction readings | Not automatically. If this act description is independently shown to fall under an exceptionless prohibition, its negative member is excluded (`Categorical` control). Identical reports do not imply identical rational apprehension or correct application. q.94 a.4 expressly distinguishes common principles from particular judgments and admits distorted judgment. | Show why intentional killing of the innocent violates a rationally regulated human good under the exact description; defend the practical inference and access to relevant circumstances. The present q.94 slice does not supply a God-design guarantee that every conscience report is correct. A further divine-grounding/access argument must carry its own premises. |
| Railton: *Moral Realism* pp.171–174,193–195, `STMT-RAILTON-FALLIBLE-MORAL-LEARNING` | Same reports and abstention can occur despite different relevant natural circumstances. Holding the **full proposed natural basis and its constitutive criterion** fixed while varying rightness is excluded on that identification, as illustrated by `NaturalBasis`. The basis output is not just a report of current desire. | Defend the naturalistic evaluation and the impartial consideration of affected interests; show that the actual access process is sensitive to those facts. Railton explicitly allows feedback failure, reversals and repression; no infallible report classifier follows. His rightness criterion does not here establish this prohibition as categorical, and his contingent-reasons account must not be redescribed as binding every indifferent agent. |
| Boyd: *How to Be a Moral Realist*, reprint §§4.4–4.5, pp.332–337, `STMT-BOYD-EMPIRICAL-MORAL-INQUIRY` | The toy pair is not certified as a same-full-basis pair under homeostatic naturalism. Human goods and mechanisms, not bare consensus, regulate inquiry. Approximate truth and causal reference can permit serious errors; the source does not make identical coarse appearances exact access data. | Defend the goods/homeostasis account, sufficiently approximately true background beliefs, and a causal/observational relation that is epistemically relevant here. A single Boolean basis is only an explicit idealized constitutive constraint, not a reduction of Boyd's cluster theory to an exceptionless test. |
| Enoch: *The Epistemological Challenge to Metanormative Realism* §§5.1–5.3, pp.427–434, `STMT-ENOCH-THIRD-FACTOR-ACCESS-REPLY` | No universal pair-admissibility conclusion follows. Fundamental normative truths are treated as necessary in the counterfactual discussion (p.433); varying them while fixing everything else is not a licensed possible-world construction. Equally, the modest correlation alone is no proof of fiber invariance. The theory need not supply a perfect classifier to avoid skepticism. | Defend the qualified independent value of the evolutionary aim, the belief/action mechanism and sufficiently good starting points/reasoning. To derive **this categorical prohibition**, supply further first-order normative premises: qualified pro-tanto survival value does not entail it. Noncausal normative connections are not excluded merely because they are not causal tracking. |

Enoch §5.1, pp.427–429, deliberately weakens the correlation to be explained and
uses reasoning from adequate starting points. Section 5.3, pp.430–432, qualifies
survival's value (not always good, overriding, ultimate or intrinsic), separates
selection's causal influence on belief from its normative connection to truth,
and allows residual luck. Note 44 (p.432) distinguishes explaining the correlation
and possibly defeating a defeater from directly justifying beliefs. Replacing
these with `SufficientBasis`, a biconditional or universal correctness would
strengthen his actual claim. We rejected that attribution. The control instead
shows what a *separately defended* sufficient normative bridge would buy, without
requiring a second causal influence.

Railton pp.193–195 explicitly allows opposite social tendencies and persistent
exclusion; Boyd §§4.4–4.5 makes approximate truth of background theories and an
epistemically relevant connection substantive. Aquinas q.94 a.2 ad2 and a.4 ad3
require inclinations to be regulated by reason, and a.4 co. distinguishes
particular practical conditions from common principles. Consequently we also
rejected three shortcuts: current desire as the complete natural basis,
unanimity as rational apprehension, and a theological label as a reliability
proof. These are findings about the existing exact readings, not refutations of
their strongest access arguments.

### Consequence and remaining investigation

The perfect classifier targeted by #647 is an extensional predicate on **all**
admitted states. Its nonexistence is stronger than failure of a particular
algorithm, but it does not negate fallible justified belief, real moral truth,
noninferential rational insight, or a categorically binding reason. Conversely,
its existence (especially the constant categorical classifier) provides none of
those epistemic achievements. `FITNESS-TRUTH-BOUNDARY` (#651) already supplies the
separate belief/desire compensation mechanism with successful identical
responses. We reuse that result as a scope boundary; the present test adds
moral question/model-class restrictions, not an evolutionary explanation or a
frequency claim.

The next discriminator for #563/#699 is a defended **case-specific normative
inference and access account** for the same fixed act description. For each
account ask which full basis/starting points it requires, which differences it
forbids, and what grounds actual access to them; do not declare a counterworld
admissible by toggling a bit. A categorical prohibition, its recognition and a
reason binding an indifferent agent are three distinct obligations. Nothing in
these controls derives permission to harm or ranks the four accounts.

Intended and actual root-premise change: **none**. No ordinary philosophical
premise is added to the theorem: its restrictions are explicitly internal
mathematical model classes. No root argument, existing premise, claim or source
interpretation is changed. This does not defend any restriction's actual
instantiation or close the moral route. The successful attempt records a bounded
comparison, not success at establishing its philosophical targets.

The claim/type self-sweep compares the complete statement/argument/result prose
with `Controls`: ThinControl is a negated existential classifier; NaturalControl
has both outward failure and enriched success on a subtype; CategoricalControl
supplies a true norm with a false report; SufficientControl states a one-way
positive consequence and enriched failure on a different subtype. Every positive
existence is scoped to its own model class; no global impossibility, knowledge,
probability, source-derived norm or categorical authority is asserted. The
challenge was frozen before proof checking. Exact final verification belongs to
delivered-head build, binding, Comparator and NanoDa in CI.

Development evidence for the shared-service experiment: preview workspace
`~/.cache/agent-work/truth-core-shared-preview`, clean HEAD
`db603d3140e92c4b1ca653ab2098a0189a70653f`, session `master-20261029`, path
`Scratch/issue703/Combined.lean`. Full definitions plus Solution, with the new
local import inlined and the existing characterization imported, were accepted
without diagnostics at version2, content SHA-256
`06c2833d429f17342870b90e5b905bd0f25a5e5e240e4993c31154774bbfc5f6`.
The first edit exposed a beta-reduction/rewrite mismatch, repaired by stating the
explicit target with `change`; its subsequent warm edit cost 0.227s service and
0.296s client with negligible lease wait. A single same-content CLI comparison
under the shared lease (`worker_env.py -- lake env lean /tmp/703-combined.lean`)
succeeded in 0.70s. The first submission instead waited 70.35s for the lease and
had 14.96s client request time: warm elaboration gains do not establish better
multiworker throughput. A corpus-record query correctly bound the canonical
workspace, HEAD and Enoch record SHA-256
`a1db80a15a69d723a45f685af58a5b93977dd7c70e277108aa1b97dab4d7c704`;
no corpus speedup is claimed. Retain the shared service for warm proof edits,
measure contention before throughput claims, and keep final CI authoritative.
The frozen Challenge SHA-256 is
`7c1e280b4197fa7f16b947684a2b1c76a4ce92abf53ab84de032ec17204f2570`.

### Hard-case research: Railton's obligation/reason distinction

The materialized `RAILTON-MORAL-REALISM-FULL`, pp. 201–204, gives a
stronger reply than the absence of categorical reasons might suggest. Railton
holds that variations in personal desires do not exempt a person from moral
obligation, while accepting that a rational agent may lack an instrumental
reason to comply. In footnote 41, p. 203, he contrasts his view with Harman's
and says that Hitler morally ought not to have killed six million Jews. This
is a specific moral judgment, not a demonstrated exceptionless rule covering
every deliberate killing of an innocent nonthreatening person, nor a reason
independent of the offender's ends. His p. 204 proposal to alter social
arrangements to bring individual and social rationality closer offers a
practical response, not the missing categorical-reason implication. The
adequacy of his impartial criterion and its application to the stipulated
sexual-violation and killing cases remain open. Identifying failure to prove a
prohibition with permission would erase his explicit distinction.

### Same hard questions and competing answers (#699)

The shared questions below refine the existing `Q-NORMATIVE-REASONS` and
`Q-MORAL-AUTHORITY` comparison, not a new score. The acts are (1) sexual
violation without consent and (2) deliberately killing an innocent,
nonthreatening person, with gain, indifference and no anticipated punishment.
A sourced account is a proposed answer; the entries do not certify it or apply
an author's whole theory by fiat.

| Account | Case and indifferent agent | Conflict and open bridge |
|---|---|---|
| Catholic natural law | ST I–II q.94 a.2 co. identifies practical good to be pursued, evil avoided, and preservation of life among natural-law matters. II–II q.64 a.6 co. argues against killing the innocent, grounded in the victim’s nature and common good; ad 1 qualifies this in the case of a divine command. This is a sourced case-specific answer, not a verified universal without exception or a demonstrated categorical-reason bridge. The cited q.94 passage alone does not derive either precise prohibition, and q.154 a.7 condemns certain forced violations and also uses a broader abduction category; it does not establish a prohibition of every act satisfying our consent-based description. The natural-law route proposes obligation grounded in rational human nature and eternal law; desire and punishment are not its stated criterion. | Show the case facts fall under relevant exceptionless norms, why practical standards bind this person, and how the divine-grounding link works; q.94 a.4 also allows error in particular conclusions. In promise versus preventing serious harm, both recognized goods do not alone specify the overriding obligation. |
| Railton, naturalistic realist | Impartial rightness counts affected interests equally; moral obligation can apply despite an agent's lacking instrumental reason (pp. 201–204). His specific condemnation of mass killing is above. The present source slice does not derive either universal case prohibition, and he rejects a reason independent of all ends. | His impartial assessment calls for comparison of all affected interests, not merely the offender's; the adequacy of aggregation and application remains open. A categorical-reason requirement is a disputed extra premise, not built into his view. |
| Enoch, non-naturalistic realist | His independently normative survival-value premise and third-factor access reply (§§5.1–5.3) offer a substantive realist response, not the first-order case norms. The sourced fragment does not establish either prohibition or a categorical reason for this offender. | Defend the normative starting point, qualified epistemic connection, and case-specific first-order norm and reason; a pro-tanto good of survival can be outweighed. An additional priority principle is needed for the selected conflict. |
| Gibbard, expressivist | Planning and coordination, with inferential relations among normative commitments, offer action guidance and condemnation without requiring stance-independent moral truth (Reply to Commentators, pp. 535–544). The existing plan semantics is an analyst reconstruction, not his indicative semantics. This slice does not establish that he specifically endorses either hard-case norm or that an indifferent offender has a categorical reason. | A suitably committed plan can rule out a violation and guide action; which plan or priority to adopt, and why it binds an indifferent agent, remains a substantive question. No refusal to derive a realist prohibition licenses an act. |

#### Stronger typed controls and targeted source correction

The initial Boolean certificate repeated the existing #708 access control and
did not model the two goods; it was removed before merge.
`HARD-CASE-TYPED-CONTROLS` fixes human roles, separate
actions and contexts, nonconsent, deliberate killing, innocence and lack of
threat, indifference, benefit, lack of punishment and feasibility; it then
varies only the supplied normative verdicts. One witness has both prohibitions
and reasons; another denies both supplied prohibitions; a third retains both
prohibitions without the supplied reasons. This is an omission test for the
explicitly thin factual profile, not a model of every rival's stronger
assumptions. False prohibition does not entail permission.

The conflict model distinguishes promise keeping and serious harm prevention
as two goods. It recognizes both, makes each of two feasible alternatives
realize its corresponding good but not the other, and supplies two ideal
frames selecting opposite alternatives, each with a feasible ideal successor.
The recognition and realization assignments are stipulated, not discovered
moral truths; no priority principle or empirical possibility is established.
The model does not derive either priority from a source. A deontologist may
assign strict priority to the promise under a stated principle; a consequentialist
may instead prioritize the prevention of grave harm under a stated rule.
Neither rule follows merely from recognition and feasibility of both goods.

The new `AQUINAS-ST-II-II-Q64-A6-EN` pins and materializes the public-domain
1920 English translation (New Advent), q.64 a.6 co. and ad 1, including the
argument about love of human nature, common good and the divine-command reply.
The source's divine-command qualification cannot be erased by citing only
the broad conclusion. How Aquinas reconciles the two is an interpretive issue;
the present record does not decide it. No categorical reason for an
indifferent agent follows merely by labeling an action unlawful.

Gibbard, *Reply to Commentators* pp. 541–542, distinguishes permitting,
forbidding, and requiring oneself in a hypothetical situation from picking
between alternatives one takes to be eligible. His action-guidance reply is
therefore stronger than mere emotional disapproval. It does not automatically
yield the content of the agent's plan, an unconditional categorical reason,
or the relevant conflict priority. The analyst's material-conditional plan
semantics remains separate from Gibbard's discussion of indicatives.


The materialized translation `AQUINAS-ST-II-II-Q154-A7-EN`, read with
a.1 and a.6, supplies a historically specific sexual-violation answer. In a.7
co., forcible unlawful violation of a virgin is one case of the category he
classifies as lust. His category also includes removing a woman against her
father's wishes when she consents, and includes abducted widows and nonvirgins.
In ad 4 he says a newly married husband's violence is sinful while excluding
it from this particular rape classification. In a.1 and a.6 the analysis
includes patriarchal authority, marriage and virginity; its classification
cannot be substituted for modern nonconsent or read as a general theory of
sexual autonomy. The offense's factual application to every possible victim,
and the alleged end-independent reason for this offender, are not established
by this passage. Nor does withholding that broader generalization endorse any
act. This stronger historical reply applies to its specific forced example;
the rival Enoch and Gibbard sources recorded here still do not supply specific
case norms, whereas Railton supplies the impartial criterion and a distinct
explicit example of wrongful mass killing. Each account's further bridge is
judged on its own commitments.

`HARD-CASE-GOODS-CONTROL` composes the typed certificate with two further
independently supplied relations. The same victim's bodily integrity is
classified as a good and as damaged by the violation; the same victim's life
is classified as a good and as damaged by the killing. Both compared verdicts
share those exact classifications and all hard-case facts, yet one supplies
both prohibitions while the other supplies neither. The relations also have
negative instances, so neither is simply true of everything. These are finite
analyst assignments, not causal explanations, real-world facts, a historical
claim, or a substantive rule that damage entails prohibition. A richer
account may reject a verdict under its own supplied norm; no anti-realist or
realist is attributed the negative assignment. The negative prohibition is
not permission. The previously frozen typed certificate remains unchanged.

## Moral supervenience: what follows, and what does not (#191/#249)

The sourced Blackburn claim `STMT-SUPERVENIENCE-EXPLAINED-BY-PURPOSES-OF-MORAL-TALK`
records why respecting a supervenience requirement may be part of competent
moral discourse. Its Lean predicate represents **one explanation edge**, not
the constraint on judgments itself, the dependence of moral *facts*, or a
proof that moral realism is false. The existing `MORAL-DATA-DO-NOT-CHOOSE-
EXPLANATORY-ORDER` result likewise holds an intentionally limited moral-data
fixture constant while varying an explanatory relation. Neither is an
ontological supervenience theorem.

`TruthCore.Metaethics.SupervenienceProfiles` adds three independently
interpreted analyst claims over an explicitly selected set of situations:

| Claim | Exact condition | The distinction that matters |
|---|---|---|
| Weak factual supervenience | In each admitted world, equal nonmoral case profiles imply equal moral status. | The moral mapping may change between worlds. |
| Strong factual supervenience | Even across two admitted worlds, equal nonmoral profiles imply equal moral status. | This prohibits cross-world variation for the selected profile; it still supplies no ground, explanation or criterion. |
| Competent-verdict supervenience | In each competent world, equal nonmoral profiles imply equal **verdicts**. | A requirement on judgment does not guarantee that the verdicts are true or track the moral facts. |

The `strongImpliesWeak` theorem is pure same-world instantiation of the
stronger condition, and the registered `strengthens` relation is scoped to the
*same* profile. `controls` constructs three two-world/two-case tests:

1. Two distinct cases with the same nonmoral profile can agree morally within
   each world, while their common moral assignment changes between worlds
   (weak without strong; the within-world agreement is nonvacuous).
2. A world-flagged competent verdict function can respect nonmoral sameness while alleged moral
   facts do not (competence without factual weak supervenience).
3. Two profile assignments can each satisfy strong supervenience on literally the same
   selected natural profile yet disagree on the moral assignment. A
   supervenience schema therefore does not identify the correct normative
   mapping even between alternative profile assignments; whole theories may
   supply further constraints.

These are **structural surrogate models**. Their `Bool` natural field does not
establish an exhaustive base, `World` does not certify metaphysical possibility,
and neither `moral` field is independently warranted as moral truth. They do
not settle whether actual moral facts weakly, strongly or globally supervene,
whether any truthmaker exists, or whether a naturalist, non-naturalist or
quasi-realist can adequately explain the relevant dependence. A full global
supervenience comparison also needs an account of whole-world natural
isomorphism, which this selected-case signature does not provide.
The distinct **global** thesis would say that worlds matching in their entire
natural structure (under a specified whole-world duplicate/isomorphism test)
cannot differ in their total moral structure. It need not say that individual
acts with the same *thin local* description are morally identical regardless
of the rest of the world. Railton's impartial rightness, for example,
depends on the interests of **all affected people** (pp.190–191): two
otherwise similarly described acts whose effects on those people differ
need not have the same rightness, even though the worlds could still satisfy
global moral-on-natural supervenience. The broad affected-interest relations
are natural differences that a local Boolean profile can omit. To compare
global with strong **local** supervenience one would have to decide whether
the individual base already includes all contextual and relational natural
facts; without that decision, neither form has a demonstrated implication
to the other in the intended domain. No global theorem is registered.

### Three real explananda, not three strengths of one unexamined thesis

Reading the **primary** Railton and Boyd witnesses alongside the materialized
Van Roojen §3.4 reveals a more consequential comparison than the preceding
finite encoding controls. Van Roojen's broad, comparatively uncontroversial
property-difference formulation is now a source-backed statement in its own
right, with **no selected modal strength**. The other new corpus
statements/claims preserve distinct proposed explanations without assigning
any of them `Weak`, `Strong` or `Competence` merely from the shared word
*supervenience*:

| Source and precise claim | Scope and genuine explanatory resource | What does **not** follow |
|---|---|---|
| **Railton**, *Moral Realism* (1986), p.165, `Railton's proposed moral properties supervene on natural properties and may reduce to them` | Railton expressly includes moral-on-natural **property** supervenience among the coordinates of his realism and says the properties *may* be reduced to natural ones. His later pp.175–176 objective-interest basis and pp.190–191 impartial rightness offer material for a naturalist explanation rather than only a statement of covariance. | P.165 fixes neither weak/strong/global quantifiers nor an exhaustive natural base, and *may be reducible* is not a proved identity. The welfare basis does not without further impartial standards settle all-things-considered rightness. |
| **Boyd**, *How to be a Moral Realist*, reprint §5.3, pp.346–349, `Boyd proposes approximate rational supervenience of actual-case moral judgments` and `Boyd allows apparent rational-supervenience failures` | To a very good first approximation, judgments about **actual** moral cases are rationally dictated by nonmoral factual judgments **under prevailing standards of moral argument**. Boyd embeds this in *conditional mutual ratification*: current plausible general moral theories each supply conditional accounts of epistemic contact/error which largely agree on cases and evidential relations. This is a substantive realist explanation of why disagreement can persist and inquiry can correct it. | Not metaphysical sameness of moral properties, not every person's actual verdict, not all counterfactual cases, and not analyticity of the competence requirement. Boyd acknowledges apparent failures in a few actual and many counterfactual cases, proposing non-bivalence or methodological/theoretical inadequacy; the adequacy and coverage of those diagnoses are disputed. |
| **Blackburn, as reported by Van Roojen** in SEP §3.4, `Blackburn is reported to claim a special competence-supervenience advantage for non-cognitivism` | The distinctive challenge is **why respecting moral supervenience is required of a linguistically competent judge a priori, despite no analytic entailment from nonmoral to moral claims**. A merely nomic or metaphysical necessity would not itself make a competent speaker recognize the constraint. The purpose of guiding action among natural features is offered as the positive explanation. | Neither property covariance nor Boyd's approximate pattern of good reasoning alone meets this *analytic competence* challenge. The report is secondary evidence for Blackburn (1993, pp.137,143); no new direct attribution to those unread pages is made here. The existing Lean `SupervenienceExplainedByPurposesReading` encodes only the purposes-to-requirement edge, not the claimed exclusive advantage. |

The inference that needed repair in this comparison is **from a proposed natural
base or rational convergence to the very analyticity Blackburn challenges**.
Even if moral facts exactly matched a sufficient natural profile in every
relevant world, that would answer the covariance question only; it would not
show why a speaker must recognize the constraint just by understanding moral
terms. Conversely an explanation of why competent speakers make matching
verdicts does not determine whether those verdicts track an independent moral
property. Boyd's thesis is additionally **approximate and methodological**:
recasting his admitted counterfactual exceptions as countermodels to strong
*property* supervenience, or his near-agreement about actual cases as a proof
of it, changes his proposition's subject and modal scope.
Boyd also proposes an analogous rational-supervenience pattern for judgments
about **general moral theories** (§5.3, p. 348), not only judgments about
actual cases; that is a further scope component of his positive reply and
has not been smuggled into the narrower registered actual-case statement.

**Strongest live responses.** A reductive naturalist can reject Blackburn's
premise of no analytic nonmoral-to-moral entailment; the defense then concerns
whether a proposed natural property really plays the evaluative role, not a
deduction from the word *natural*. An anti-Humean cognitivist can hold that
beliefs about genuine properties guide action, and a cognitivist can allow
that analyticity imposes competence requirements (Van Roojen §3.4). These are
not demonstrations that the naturalist has explained the requirement, but they
challenge an *exclusive* non-cognitivist inference. Boyd's causal/homeostatic
and conditionalized epistemic-contact account supplies a serious positive
answer to the distinct **error and disagreement** demand. It requires a
defensible family of currently plausible moral theories, a non-question-begging
account of evidential standards, and a discriminating diagnosis of alleged
counterfactual non-bivalence (§5.3); its conditional mutual ratification is not
independent evidence if those theories silently share the same unsupported
natural-goods identification. Blackburn/Gibbard-style recognitional plans
offer an expressivist explanation of stable prescriptions but likewise need a
defensible account of why those plans are linguistically mandatory and of how
truth and error are handled. Nonreductive naturalist and nonnaturalist
explanations remain possible competitors, not refuted residual categories.

**Provisional judgment, 2026-11-11 (origin/main b9ed018a plus this source
comparison):** genuine underdetermination between the explanatory approaches,
not an established reductive or expressivist victory. The evidence now favors
*keeping these three obligations separate* because the primary texts place
different quantifiers, subjects and epistemic qualifications on their claims;
that is a source-fidelity judgment, not an assertion that the three approaches
cannot jointly hold. Railton's constitutive naturalist candidate addresses
property dependence; Boyd offers a substantive but defeasible realist reply
to diversity; the reported Blackburn challenge remains forceful specifically
against an account that invokes opaque metaphysical necessity **as its only
explanation of an analytic competence norm**. That last conditional does not
license excluding naturalist or cognitivist explanations with richer semantic
resources. More direct Blackburn primary evidence, a worked real moral-case
test of Boyd's apparent exceptions, and a genuinely defended semantic bridge
from identity or recognitional planning to the competence requirement could
strengthen or reverse the comparative assessment. An independently observed
a sufficiently systematic class of independently identified counterexamples
under the *same* nonmoral facts, prevailing standards and genuinely
determinate moral content would weaken Boyd's claimed **very good first
approximation**, after allowing for the explicitly admitted occasional
exceptions and checking the rational-reconstruction conditions. One isolated
counterexample, or simply varying Boolean assignments, would not.

The new `supports` graph edges connect Railton's explicit property endorsement
to the qualitative datum, and Boyd's epistemological proposal and exceptions
to his existing empirical-inquiry and error/progress claims; none is an
entailment edge. The `attacks` edge from
Van Roojen's cognitivist objections targets only Blackburn's **reported
comparative advantage**, never his narrower positive purposes explanation.
The argument-family bridge to the Catholic root remains **named but OPEN**:
one would first have to defend that the relevant natural/practical-good base
supports a specific moral criterion and then show why that criterion gives
binding normative conclusions. Neither property nor rational supervenience
does that work, and no root premise closes in this source comparison.

The existing candidate `MORAL-DATA-TO-EXPLANATORY-ORDER-BRIDGE` concerns
whether error, correction and objective-evil data constrain **semantic**
explanatory order. A distinct OPEN bridge would be needed from competent
verdicts to metaphysical moral-fact supervenience. Further research should
test naturalist, non-naturalist and expressivist accounts against **explicitly
compared and justified natural-base descriptions and moral-case content**;
which base each can accept is part of the question. This expands the
comparison, but establishes no source premise, rival defeat, categorical
obligation or Catholic root leaf.

## Research attempts citing this note

- [Applied the existing exact criterion to finite moral prohibition assignments and three explicitly…](../corpus/attempts/moral-identical-evidence.json)
- [Compared world-relative, cross-world and competent-verdict moral supervenience](../corpus/attempts/e2baa97d-dcff-4d9f-b3a3-b770e927a596.json)
- [Materialized and read Railton Moral Realism pp. 201–204: he retains moral obligation even where a…](../corpus/attempts/hard-moral-case-railton-reason.json)
- [Separated property, rational and conceptual moral-supervenience claims from primary evidence](../corpus/attempts/0c93e726-85fe-4dbe-a519-119c28d13fd5.json)

## Independence, truth and reasons (2026-11-26)

Railton and Boyd each defend appraiser-independent evaluative facts compatible
with a natural relational basis. Their accounts require matching the natural
basis to the property actually ascribed and assessing the causal or explanatory
link. Indifference or lack of motivation leaves open whether an instrumental
reason exists for the very act under assessment. Campbell and van Roojen clarify
how minimal truth or mistake-talk may work without supplying a robust
representational knowledge claim.

[Peter Railton reading attempt](../corpus/attempts/3a3fc228-e32b-4fe7-b0d5-09e2e5b2971b.json), [Richard N. Boyd reading attempt](../corpus/attempts/47351d71-ee81-4dc1-bfe9-d4ff8898a6d4.json), [Richmond Campbell reading attempt](../corpus/attempts/e35d15f6-2030-42ba-829a-7bbc6f83413c.json), [Mark van Roojen reading attempt](../corpus/attempts/88051a30-51f1-4c5a-9230-393be9944ef4.json).
