# Truth Core Corpus

Domain glossary for this repository (`formal-logos`, formerly `truth-core`; the
Lean namespace `TruthCore` and the `truth` CLI keep the old name). The corpus
records philosophical propositions, the formal arguments built from them and,
where a proposition is attributed to a source, the evidence for that reading.
It keeps scholarly interpretation distinct from formal verification.

The authoritative definitions are in the
[corpus model](docs/corpus-model.md#core-entities); this page only fixes the
words. For where to start, see the [docs map](docs/README.md).

## Language

**Corpus**:
The typed records under `corpus/` (sources, passages, statements, claims,
inferences, arguments, results, relations, definitions, disambiguations,
attempts, candidates). It is the canonical scholarly record.
_Avoid_: dataset, knowledge base

**Statement**:
An independently identified proposition with a Lean declaration. It is not
owned by a source and is not true or verified merely because it exists. It may
be an analyst formulation with no source attribution.
_Avoid_: fact, claim

**Claim**:
A source reading: the record that a pinned passage supports a statement under
one interpretation. Alternative defensible readings are separate claims. Only
attributed work has claims.
_Avoid_: fact, theorem, statement

**Argument**:
A composition of explicit inference applications with advertised premise
statements and a conclusion statement.
_Avoid_: proof (until it has a verified result)

**Result**:
The verification record that connects an argument to its Challenge/Solution
theorem and Comparator configuration. A verified result shows that the
conclusion follows from the premises; it does not show that a premise is true
or that a source was read faithfully.
_Avoid_: claim, proof of historical truth

**Definition** and **sense**:
A definition record fixes one sense of a term; each sense has a stable `TERM_n`
label and its own Lean declaration. A disambiguation relates the senses of one
term.
_Avoid_: using a term without saying which sense

**Attempt**:
A record of a substantive research step on named statements, successful or
not: outcome, findings, blocker and evidence.
_Avoid_: log entry, task

**Candidate**:
A research item naming a proposition, missing premise or source range to
investigate.
_Avoid_: unverified claim, backlog task

**Frontier**:
The open premises on routes to a root statement, computed by `truth frontier`.
An open premise is not a defect.
_Avoid_: to-do list, score

**Corpus Explorer**:
A read-only scholarly interface for inspecting the corpus and its links to
sources and formal verification.
_Avoid_: dashboard, editor
