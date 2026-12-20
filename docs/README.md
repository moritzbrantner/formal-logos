# Docs map

Start here. This page says which documents bind you, which are reference, and which are research records or history. A document's standing comes from this map and from [AGENTS.md](../AGENTS.md), never from its position in the tree or from words like "current" inside it.

## Read order for a new session

1. [AGENTS.md](../AGENTS.md): the contract every agent follows. Its "Current research focus" section says what work is in scope now.
2. [Agent operations](agent-operations.md) and the [systematic corpus loop](systematic-corpus-loop.md) for the task at hand. Both bind like `AGENTS.md` for what they cover.
3. [The Catholic case](catholic-case.md) for the program, root and stages of epic #143.
4. The [current handoff](handoff.md): what is in progress, what waits for the owner and the next step. It is the only handoff. A note that calls itself or another page "the current handoff" was written at its own date and is a record of that date.

Then retrieve before reading further: `truth related`, `truth context`, `truth dossier`, `truth brief` and `truth reviews` find the records, notes and earlier review findings for a statement or argument ([retrieval commands](agent-operations.md#retrieval-before-research)). Do not read research notes front to back to find your starting point.

## Names

The repository is `formal-logos`. It was called `truth-core`, and that name remains in package names, the Lean namespace `TruthCore`, the `truth` CLI, `TRUTH_CORE_*` environment variables and older prose. They all mean this project. The domain glossary is [CONTEXT.md](../CONTEXT.md).

## Standing documents

| Document | Standing | Covers |
| --- | --- | --- |
| [handoff](handoff.md) | Current state | The one current handoff, kept by the coordinator. |
| [agent-operations](agent-operations.md) | Binding | Procedures moved out of `AGENTS.md`: retrieval, worker environment, generated files, formalization steps, verification commands, self-sweep, naming, full invariant wording. |
| [method](method.md) | Binding (the research method) | Questions and answers, the ordered checks, verdicts and conditions, levels, editions, the queue. [roadmap](roadmap.md) gives the phases. |
| [systematic-corpus-loop](systematic-corpus-loop.md) | Binding for procedures | Challenge, integration, worker ownership, lanes, issue and PR contracts, committed reviews. Superseded by the method on selection and judgment. |
| [configuration-elimination-loop](configuration-elimination-loop.md) | Follow when selected | Configuration comparison and certified forks. |
| [catholic-case](catholic-case.md) | Read first for epic #143 | Program, root and stages, owner decision table (generated from `decisions/`), working method. |
| [corpus-model](corpus-model.md) | Reference | Records, definitions, senses, strength order, placement, frontier and closure rules. |
| [schemas](schemas.md) | Reference | JSON schemas of the corpus records. |
| [source-evidence](source-evidence.md) | Reference | Source witnesses, passages and offline validation. |
| [lexicon](lexicon.md) | Reference | Lexicon entries, the lexicon gate, the scout's-rule procedure. |
| [premise-dossiers](premise-dossiers.md) | Reference | Attempt format and computed dossiers. |
| [axiom-policy](axiom-policy.md) | Reference | Permitted axioms and Comparator configuration. |
| [countermodels](countermodels.md) | Reference | `truth countermodel` and omission countermodels. |
| [finite-models](finite-models.md) | Reference | Registered finite interpretations. |
| [configurations](configurations.md) | Reference | Executable configurations in `corpus/configurations/`. |
| [discover](discover.md) | Reference | `truth discover` proof-search helper. |
| [prove-sweep](prove-sweep.md) | Reference | `truth prove-sweep`. |
| [proposition-structure](proposition-structure.md) | Reference | Proposition structure inspector; its later sections are delivery records. |
| [bridges](bridges.md) | Reference | Bridge experiments; candidate table generated from `bridges/`. |
| [bridge-candidates](bridge-candidates.md) | Reference | Proposing and ranking bridge candidates. |
| [worker-startup](worker-startup.md) | Reference | Worker clones and startup. |
| [agent-service](agent-service.md) | Reference | The local Lean preview service. |
| [truth-mcp](truth-mcp.md) | Reference | The `truth-mcp` server. |
| [github-pages](github-pages.md) | Reference | The published site. |
| [alternatives-campaign](alternatives-campaign.md) | Campaign record | Alternatives campaign (#387); tables generated from `alternatives/`. |

The CLI reference is [truth/README.md](../truth/README.md). It also carries the history of the port from the retired Python tool; script paths it calls "retired" no longer exist.

## Directories

| Directory | Contents | Standing |
| --- | --- | --- |
| [decisions/](decisions/) | One file per owner decision, rendered into the table in [catholic-case.md](catholic-case.md) | Record of what was decided and when. Where a later decision or `AGENTS.md` differs, the later text governs |
| [adr/](adr/) | Four architecture decisions for the explorer web app and configuration status | Record; separate from `decisions/` |
| [reviews/](reviews/) | Committed independent reviews, one file per PR ([README](reviews/README.md)) | Evidence. Retrieve with `truth reviews ID` |
| [notes/](notes/) | Research notes linked from corpus records and attempts | Evidence for the records that cite them; never instructions |
| [alternatives/](alternatives/), [bridges/](bridges/) | Entry files rendered into generated tables by `scripts/docs_index.py` | Generated inputs; never hand-edit the rendered tables |
| [archive/](archive/) | Finished pilots, experiments and pages about retired features | History only |

## Research notes still at this level

These are research notes of the same kind as `notes/`. They stay here for now because corpus records and Lean comments cite their paths, and rewriting those citations is not a mechanical edit under the lexicon gate. Treat them exactly like `notes/`: evidence for the records that cite them, not instructions.

[act-potency-theory](act-potency-theory.md), [ayer-verification-boundary](ayer-verification-boundary.md), [bearer-capacity-exercise](bearer-capacity-exercise.md), [being-not-a-genus](being-not-a-genus.md), [causal-finite-branching-and-psr-syllogisms](causal-finite-branching-and-psr-syllogisms.md), [causal-regress-and-grim-reapers](causal-regress-and-grim-reapers.md), [creed-proposal-evidence](creed-proposal-evidence.md), [dependence-shapes](dependence-shapes.md), [essence-esse-dependence-audit](essence-esse-dependence-audit.md), [eternity-dependence-connection](eternity-dependence-connection.md), [expressivist-embedding-boundary](expressivist-embedding-boundary.md), [founding-authorization-source](founding-authorization-source.md), [hiddenness](hiddenness.md), [human-intellect-incorporeal](human-intellect-incorporeal.md), [human-intellect-organ-operation](human-intellect-organ-operation.md), [human-intellect-rival-assessment](human-intellect-rival-assessment.md), [human-intellect-subsistence](human-intellect-subsistence.md), [hume-induction](hume-induction.md), [hume-regularity](hume-regularity.md), [immaterial-intellect-reception](immaterial-intellect-reception.md), [intellectual-appetite-source](intellectual-appetite-source.md), [john-abraham-saying](john-abraham-saying.md), [kant-cosmological-inference](kant-cosmological-inference.md), [mark-forgiveness-authority](mark-forgiveness-authority.md), [mark-high-priest-answer](mark-high-priest-answer.md), [modal-quantifier-shift-models](modal-quantifier-shift-models.md), [naturalistic-moral-realism](naturalistic-moral-realism.md), [necessary-concrete-causal-powers](necessary-concrete-causal-powers.md), [necessary-individual-empty-world-fork](necessary-individual-empty-world-fork.md), [necessary-individual-quantifiers](necessary-individual-quantifiers.md), [parmenides-participation-challenges](parmenides-participation-challenges.md), [participation-grounding](participation-grounding.md), [philippians-christology](philippians-christology.md), [platonic-forms](platonic-forms.md), [power-existence-scope-boundary](power-existence-scope-boundary.md), [principle-parity-challenges](principle-parity-challenges.md), [proclus-unity](proclus-unity.md), [psr-scope-countermodels](psr-scope-countermodels.md), [retorsion-dilemmas](retorsion-dilemmas.md), [rowe-evidential-evil](rowe-evidential-evil.md), [russell-existence](russell-existence.md), [stevenson-disagreement](stevenson-disagreement.md), [supertasks](supertasks.md), [teleonomy-comparison](teleonomy-comparison.md), [typed-physics](typed-physics.md), [wittgenstein](wittgenstein.md).

## Historical pages still at this level

Finished pilots, inventories and showcases, kept in place for the same reason. They describe the state of the work at their date.

[definitions-audit](definitions-audit.md), [history-contrastive-controls](history-contrastive-controls.md), [modal-d](modal-d.md), [modal-logic-mvp](modal-logic-mvp.md), [modal-ontology-120](modal-ontology-120.md), [necessarybeing-survey-inventory](necessarybeing-survey-inventory.md), [objective-truth-pilot](objective-truth-pilot.md), [resurrection-pilot](resurrection-pilot.md), [showcase-naturalism](showcase-naturalism.md), [showcase-verificationism](showcase-verificationism.md).

## Adding a document

- A research note goes in `notes/` and is linked from the record or attempt it supports.
- A review goes in `reviews/pr-NNNN.md` in the PR it reviews.
- An owner decision goes in `decisions/`; then run `python3 scripts/docs_index.py --write`.
- A new standing document at this level needs a row in the table above.
