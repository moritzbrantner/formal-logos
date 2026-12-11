# truth-core

`truth-core` incrementally turns philosophical literature into explicit Lean 4 statements and machine-checked arguments.

The MVP deliberately keeps source evidence, proposition identity, source interpretation, inference, and mechanical verification separate. A claim attributed to a source takes the whole path; an analyst formulation of a premise or argument, which is the default for new work, skips the source steps (1, 2 and 4): attribution is deferred and it needs no source, passage or claim record ([Logic first](AGENTS.md#logic-first-attribution-when-selected-owner-directions-2026-11-05-and-2026-12-11)):

1. for an attributed claim, register stable primary works and immutable passage witnesses;
2. for an attributed claim, materialize and read the verified source text before formalization;
3. store statements as independently identified propositions;
4. for an attributed claim, link source readings to statements through claims without making provenance part of statement identity;
5. represent logical moves as explicit inference applications rather than overloaded graph edges;
6. compose inference applications into arguments;
7. state arguments independently in `Challenge.lean` and prove the same statements in `Solution.lean`;
8. verify the statement/proof boundary with the repository's Rust Comparator.

The public Palomar registry currently targets research mathematics. This repository therefore uses Palomar's mechanical architecture without pretending that its philosophical entries are public Palomar registrations.

The repository is `formal-logos`; `truth-core` is its former name and survives in package and tool names. Agents and contributors start from [AGENTS.md](AGENTS.md) and the [docs map](docs/README.md).

## Read the current findings

The [current case for God’s existence](https://moritzbrantner.github.io/formal-logos/case/god-exists/) brings together recorded judgments and the arguments that use them. From the repository root, build the CLI with `cargo build --locked --release -p truth`. Then try any of these commands.

```bash
target/release/truth synthesis
target/release/truth synthesis --question "What supports one common giver for every actual recipient?" --limit 2
target/release/truth synthesis STMT-MAXIME-ENS-CAUSES-BEING-OF-ALL
```

The question lookup gives the recorded assessment, its scope, the proposed next test and the statement IDs to explore. The statement synthesis connects current findings to the premises of specific arguments. When several routes reuse a premise, you can see which conclusions depend on it. The read-only MCP exposes these entry points through `research_synthesis`. [Research tools](docs/truth-mcp.md#tools)

## Research strategy: explore competing frameworks

The overarching goal remains a rigorous investigation of the case for Catholicism and its strongest alternatives. In the foundational phase, Truth Core explores combinations of propositions, philosophical views, rules and semantic assumptions, including different routes toward a necessary concrete being. A framework's primitive commitments may be contested: they are explicit inputs to an investigation, **not questions that must all be independently settled before the investigation can proceed**.

For each declared framework and semantic profile, reuse verified arguments to derive consequences; seek weaker sufficient assumption sets and other routes to the same target; identify inconsistent combinations; witness coherent alternatives with models; and preserve unresolved branches. Explore the effect of accepting, rejecting or changing a consequential low-level commitment. Formal models and Lean theorems certify only the encoded consequences, not that the framework accurately describes reality.

Conditional derivations, minimized premise sets, countermodels and discriminating forks count as progress even when no assumption becomes established. Report those discoveries separately from root-frontier closure. The existing standards for sourcing attributed claims, preventing premise smuggling, checking proofs and claiming an established root conclusion remain unchanged. See [the agent research contract](AGENTS.md#conditional-framework-exploration-owner-direction-2026-10-31) and [configuration elimination](docs/configuration-elimination-loop.md).

## Corpus model

The canonical corpus is **not a DAG**. The global structure may contain mutual implication, contradiction, equivalence relations, or other cycles. A particular proof/explanation may still be projected as an acyclic derivation for visualization.

A statement remains independent even when later work suggests that another statement is textually identical, definitionally equal, logically equivalent, translation-equivalent, philosophically equivalent, or historically intended as the same thesis. Those are additive relations; they do not silently merge IDs.

Source provenance follows a separate `Source → Passage → Claim → Statement` path. A passage identifies reproducible primary-text evidence; a claim identifies an interpretation of that evidence; a statement identifies the proposition used by formal logic.

See [`docs/corpus-model.md`](docs/corpus-model.md) for the entity boundaries and [`docs/source-evidence.md`](docs/source-evidence.md) for the provenance and verification model.

The [modal-ontology 120-proposition research inventory](docs/modal-ontology-120.md)
preserves the owner's 2026-10-26 exploratory question set with stable intake IDs,
explicit unverified status, and routes into existing proof/countermodel issues.
Its intake IDs are not duplicate canonical statements or verified results.

The [principle-parity challenge inventory](docs/principle-parity-challenges.md)
groups investigations of selective standards and special pleading across
causation, epistemic reasons, explanatory adequacy, moral authority and
self-application. Its `PP-xx` identifiers are research intake labels, not
new truth statuses, proof edges or canonical proposition identities.

## Why the corpus starts with the Greeks

The seed corpus starts with Plato and Aristotle so later writers can reuse rather than reinvent earlier concepts and source references. In particular, later Aquinas work can point back to Aristotle and Plato through stable classical locators.

Source records preserve conventional citations (Stephanus for Plato, Bekker for Aristotle) and CTS work identifiers where available. Passage records additionally pin the exact digital edition, immutable repository revision, Git blob SHA, and CTS extraction range used by source-derived claims. The Lean declarations contain concise provenance notes, while JSON claims preserve the source-reading relationship separately from statement identity.

## Repository shape

```text
TruthCore/                      Lean source of truth
  Greek/                        source-derived formalizations
  Results/                      verified theorem modules
corpus/
  sources/                      bibliographic/work records
  passages/                     immutable primary-source witnesses and ranges
  statements/                   independent propositions
  claims/                       source interpretations pointing to statements
  inferences/                   explicit logical rule applications
  arguments/                    compositions of inference applications
  relations/                    optional semantic relations; cycles allowed
  candidates/                   small queued source-research tasks
  results/                      mechanical verification metadata
results/<RESULT-ID>/            Comparator configurations
scripts/source_evidence.py      check source records/materialize selected passages
truth/                          Rust corpus validation, navigation, and research CLI
verifier/                       Rust Comparator implementation
scripts/verify-result.sh        run Comparator for one result
scripts/bootstrap-verifier.sh   build pinned verification tools
apps/corpus-explorer/           static Worldview Explorer site (GitHub Pages)
```

There is intentionally no RDF, graph database, embedding index, identity resolver, or application database in the MVP. Those can be derived later from the verified corpus if a concrete need appears.

## Quick start

Requires Lean via `elan`/`lake` and the Rust toolchain.

```bash
cargo build --locked --release -p truth
target/release/truth check   # includes the offline source-evidence bindings
lake exe cache get   # prebuilt Mathlib, once per Mathlib/toolchain bump
lake build
target/release/truth status
target/release/truth next
target/release/truth frontier --reaching-root
target/release/truth index search 'act potency'   # records and research notes
target/release/truth brief STMT-EXCLUDED-MIDDLE    # prior work on a premise (AGENTS.md)
```

`lake build` compiles the source formalizations and proved `Solution` modules. Deliberately incomplete `Challenge` modules are kept out of the normal default build. Mathlib is the one external Lean dependency (AGENTS.md invariant 14); `lean-toolchain` pins the exact Lean version its pinned release requires.

### Source evidence

Before formalizing a source-derived claim, materialize its pinned passage instead of relying on model memory:

```bash
python3 scripts/source_evidence.py materialize ARIST-PHYS-I-4
```

The materializer fetches the exact edition at its immutable revision, verifies its Git blob SHA, extracts the configured CTS range where available, and writes normalized UTF-8 text under `.cache/truth-core/sources/`.

CI and routine local checks validate source metadata and claim bindings offline.
There is no full-source refetch gate. Source acquisition is part of selected
research through `materialize <PASSAGE-ID>`; external availability and page drift
do not control repository CI.

`target/release/truth check` refuses any formalized claim that does not resolve to exactly one registered passage witness. This checks the recorded **source binding**, without certifying current source availability or bytes. Whether the interpretation is faithful remains a separate scholarly/review question.

### Comparator verification

The repository pins the verifier revisions used by its bootstrap script. On Linux:

```bash
scripts/bootstrap-verifier.sh
scripts/verify-result.sh PLATO-TIM-28A-28C-COSMOS-CAUSE-A
scripts/verify-result.sh PLATO-TIM-28A-28C-COSMOS-CAUSE-B
```

The Rust Comparator builds the Challenge and Solution independently in Landrun, exports their Lean environments, checks that the advertised theorem and its transitive statement environment match, and rejects non-permitted axioms. Lean checks the freshly built solution; the configs also enable NanoDa as an independent kernel check.

Configs permit no axioms, except that a result whose Solution imports Mathlib may permit exactly `propext`, `Classical.choice` and `Quot.sound`; see [the axiom policy](docs/axiom-policy.md), which also explains how to rebuild the verifier after a toolchain bump (`lean4export` must match the pinned Lean version; the bootstrap needs `go` and `cargo`).

For a standalone worker clone, see [worker startup and evidence handoff](docs/worker-startup.md) for the preparation command, cache boundaries and three-item trial evidence.

The local bootstrap is intended for reproducible development. Palomar's hosted service has additional registry, policy, sandboxing, disclosure, and editorial machinery that this MVP does not reproduce.

## Seed corpus

The initial vertical slice contains:

- **Plato, _Timaeus_ 28a** — a broad causal-principle reading and a stronger distinct-cause reading, intentionally stored as separate source claims and separate statements.
- **Plato, _Timaeus_ 28b–28c** — the cosmos is treated as something that came to be.
- **Two corresponding arguments** — explicit inference applications derive a cause, or a distinct cause, from the relevant causal principle plus the generated-cosmos premise.
- **Aristotle, _Physics_ II.3, 194b–195a** — a first source-derived four-causes classification statement.
- **Aristotle, _Metaphysics_ IV.1, 1003a21ff.** — two readings of inquiry into being qua being.
- **Aristotle, _Categories_ V, 2a11-19** — a primary-substance definition that preserves the two subject-relations introduced in I.2.
- **Aristotle, _Physics_ III.1, 201a10–11** — a weakest relation-preserving definition of change and a separate outcome-indexed reading supported by the immediate examples.

None of these records claims that Lean establishes the historical or philosophical truth of a premise. Source-evidence verification establishes which primary-text witness was consulted; source fidelity remains a distinct research/review question; Lean/Comparator establishes only the formal consequence encoded by a verified argument.

The [Platonic Forms foundation](docs/platonic-forms.md) adds bounded readings from
Phaedo, Parmenides, Republic and Timaeus, with separate classificatory, causal,
exemplar and self-predication commitments and a finite compatibility model.

## Corpus Explorer

The first web application is a static Next.js explorer of the canonical `corpus/` records. It is managed as a Bun workspace with Turborepo so later applications can be added under `apps/` without giving this read-only explorer its own database.

```bash
bun install
bun run dev
```

Run `bun run typecheck`, `bun run test`, `bun run lint`, and `bun run build` to validate the web application. The production build writes the static site to `apps/corpus-explorer/out/`.

The homepage is the Worldview Explorer (#2220): one proposition at a time to accept, reject or skip, with what follows and what conflicts kept separate from the corpus's own statuses (`docs/github-pages.md`). Statement, result, definition, lexicon and claim pages expose the canonical records, and premise dossiers collect source readings, previous attempts, and remaining blockers without promoting them to verified consequences.

## Worker loop

See [`AGENTS.md`](AGENTS.md); its [permanent invariants](docs/agent-operations.md#permanent-invariants-full-wording) govern. Two of them, in short:

> A source worker must materialize and read the pinned primary text before formalizing a source-derived claim (invariant 2); a logic task's analyst formulation makes no source claim.
>
> A proof worker must never smuggle a stronger premise into an existing proof (invariant 9). A missing premise may instead define a separate, explicitly labeled framework branch; investigate its consequences and countermodels, and seek source evidence when making a source-attributed claim.

This makes both source uncertainty and failed proof attempts useful: they expose exactly which evidence or philosophical commitment still needs to be reviewed, sourced, and formalized.
