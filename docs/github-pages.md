# GitHub Pages

`apps/corpus-explorer` is a static Next.js export and is deployed by `.github/workflows/pages.yml` on every push to `main`. The site shows the commit it was built from, the commit time and the build time, in the footer and on the state page.

## What the site shows

- `/` — the **Worldview Explorer** (#2220): one recommended proposition at a time, from the statements on routes that reach the root (premises only; intermediate conclusions arrive as consequences). The upper part shows the proposition, its linked senses (quoted from their definition records), why it is shown, its recorded support and rivals, and links to its statement, dossier and Lean declaration; the lower part holds Accept, Reject and Skip (buttons, ←/→/S keys, or a horizontal swipe; vertical scrolling and links never decide). Answers use the assumption explorer's local belief profile. After each answer the page reports only the change in what follows: **Follows (checked)** when one Lean-checked result has all its premises accepted explicitly, **Candidate — not checked** when a conclusion is reached only by chaining recorded arguments through matching statement IDs (owner answer #2220.Q3). Both appear as toasts and in the session's consequence history; withdrawn support is shown as "No longer follows". A certified incompatible core or a collision with a rejected statement pauses the deck for an explicit repair (withdraw an answer, clear a rejection, cancel, or keep the conflict flagged). The recommendation is deterministic and the same for everyone with the same answers: a premise that completes a checked route first, then one that advances a route, then entry points by how many checked routes use them; skipped cards come last. It is navigation, not a ranking of truth. Card details load from static JSON buckets under `/deck-data/` (`src/lib/worldview-deck-data.ts`); the logic is `src/lib/worldview-deck.ts`. Visual direction B ("Instrument", owner pick #2220.Q4) with the OFL fonts Inter and JetBrains Mono from npm (#2220.Q5).
- `/graph` — the **epistemic frontier**: a full-width network of proposition dots and explicit inference junctions, with the open premises highlighted and a synchronized research queue. It retains saved deep links and proof-exploration state, and stays until #2236 replaces the legacy views.
- `/forest` — competing conclusions as expandable AND/OR argument trees, with hypothetical premise reversals explicitly kept separate from verified refutations.
- `/forest/assumptions` — a complete, recursively expandable single-goal AND/OR tree with locally saved hypothetical True/False choices, unsaved shareable previews, and reviews of certified incompatible cores. Search keeps exact text/ID matches first, then prioritizes propositions near the focused goal and premises that could complete a recorded result route. Arguments show satisfied, unresolved and denied *hypothetical* premises and are ordered by current readiness and recorded evidence; derived implications appear nearest the focused goal first. None of these display rankings changes corpus statuses, verification, or conflict certificates.
- `/guide/classical-god` — a three-step, ordinary-language walkthrough of the supplied perfect-root → positive intellect/will → classical-God assembly. It links the exact corpus inputs, Lean proof records, statement and source dossiers, countermodel status, the argument forest and the full network. It shows the selected God-root frontier's current route costs without turning conditional derivations into premise truth.
- `/state` — the **state of the case** (#200): the root and the six stages with their status, the individual open premises that reach the root (alphabetical, with source-status labels), the closed statements on the root's paths, the verified derivations on those paths, and the recorded alternatives (refuted or not) and objections.
- `/statements/<ID>` — one statement: where it stands, what establishes it, its source witnesses (stating claims and `supports` relations), the arguments that use it, its relations, and its Lean declaration with a link to the source line.
- `/dossiers/<ID>` — one premise dossier: source readings, definitions, competing interpretations, attempts and blockers, and root-route contribution, all derived from the canonical records.
- `/results/<ID>` — one result: verified derivation or transcription, conclusion and premises with their status, the advertised theorem as frozen in the Challenge module, the Comparator configuration (permitted axioms, NanoDa), and the proof projection.
- `/definitions` and `/definitions/<DEF-ID>` — the terms (#204): every disambiguation with its resolution, and each definition with its basis, source claims or stipulation note, Lean declaration and the records that use it. Statement, claim and result pages show the senses they depend on; a result page collects them from the argument, its conclusion and its premises.
- `/claims`, `/sources`, `/candidates` — the source readings, witnesses, and source-range research candidates. Earlier specialist pilots (`/modal`, `/objective-truth`, `/skeleton`) remain reachable under **Reference** rather than primary navigation.

The state, statement and result pages take every status from `truth frontier --json` (`truth/README.md`); the guide requests that same report with `--frontier-root STMT-NECESSARY-CLASSICAL-GOD-ROOT`. Reports are cached per root at build time (`src/lib/site-state.ts`, through `src/lib/truth-cli.ts`), so the build needs Cargo: it runs `cargo build --locked --release -p truth` once per process (an incremental no-op when current), or uses the binary named by `TRUTH_CLI` without rebuilding or validating its freshness. The override must point to a current compatible executable (an absolute path avoids working-directory ambiguity). Restart the process after changing CLI sources; build-time report caches are not live views. The explorer does not re-implement the closure rules, statuses, floor criteria, stages or dependent walks on any page (#507); it reads them from the report (`docs/corpus-model.md`). A self_evident marking shows its basis, whether the criterion holds and its recorded disagreement on the statement page, the state page's floor section and the graph details. The report's `closed_statements` gives the rule that closes each statement (`proved`, `self_evident`, `alternatives_refuted`, `via_transcription`). Its `established_statements` lists the statements reached from self-evident or defended statements through verified results only. A statement can be closed (off the frontier) without being established: the skeleton proves the root from open premises. Lean declarations are located by a textual scan of `TruthCore/` (`src/lib/lean-source.ts`), including indented declarations and namespace boundaries; snippets retain source indentation and line numbers. This index locates text and does not verify Lean syntax or proof meaning.

## Setup

The Pages build sets `GITHUB_PAGES=true`, which configures the app's `basePath` as `/formal-logos` for the project-site URL. The root Turborepo build declares this variable as a hashed task input, so normal and Pages builds cannot restore each other's output. Local and ordinary CI builds keep the root base path.

GitHub requires the repository's Pages publishing source to be set to **GitHub Actions** once in **Settings → Pages**. The normal `GITHUB_TOKEN` cannot enable Pages for a repository that has never had Pages enabled.

The deployment workflow uploads `apps/corpus-explorer/out` with `actions/upload-pages-artifact` and deploys it with `actions/deploy-pages`. When GitHub Actions cannot start (for example because of an Actions budget), nothing deploys and the site stays at its last build; the commit shown on the site makes that visible.

## Epistemic Frontier graph

`/graph` defaults to a compact force-connected global network with a synchronized
research frontier. The graph dominates the workspace, while secondary controls live
under **More views and filters** and the research queue occupies a narrow inspector.
Community colors and structural leaves describe inference connectivity, not confidence.
Round proposition dots and small square inference junctions preserve the AND-premise
structure of arguments. Rings distinguish establishment, conditional closure and
bare, supported or stated frontier; the visible legend and optional **Frontier highlighted**
emphasis reveal the frontier dots without inventing a geometric boundary. The
default dashed research-link layer adds the corpus's recorded alternatives,
attacks, refutations and claim/argument evidence. For claim and argument relations,
the map projects the original record through its statement or conclusion; selecting
a belief exposes the original record and any research note. Those links affect
visual proximity, not proof, closure or inference-component counts. The overlay can
be hidden with **Recorded research links**, and `relations=0` preserves that choice
in the URL. Hiding the overlay does not move the stable map positions. Readings
with neither an inference nor a recorded research link (singletons) are
omitted from the initial canvas, but stay searchable and can be shown by clearing
**Hide singletons** under the advanced controls. Structural
leaf filters (no supporting inference / no consumer inference) are independent of
frontier obligations. Edges end at the centre of each dot: the network markers
place both React Flow handles on the visible symbol, not on the larger hit box.

The graph data is not embedded in the page. The build writes static JSON buckets
under `/graph-data/` (`src/lib/graph-buckets.ts`, emitted by the route handler
`src/app/graph-data/[file]/route.ts`); the page ships only their manifest. A
bucket is a union of whole layout components (inference steps plus recorded
research links), so no step or link is cut and a root-path, focus or local view
is complete once its node's bucket is loaded. The `root` bucket holds every
component with a statement in `reaching_root_statements` of
`truth frontier --json` (the statements whose upward argument walk reaches
the root, `root_route` aware) and is the default overview. Other linked
components are grouped by their most frequent import area
(`scripts/root_imports.py`), singletons separately, each with its own layout
computed at build time. **Graph data** lists the buckets; any can be loaded, or
every one (`b=all`). `lookup.json` (ID → bucket) loads when the URL addresses a
node, and `search.json` when a text query is typed. Facet filters for lane, area
(the import area of the Lean namespace), closure (established, conditional,
bare, supported or stated frontier, neither), linked record kind (claim, argument, result,
inference, research link) and root reachability live in the URL (`lane`,
`area`, `closure`, `rec`, `reach`). Each bucket's manifest entry counts these
facets, so with a filter active only the default buckets (kept as dimmed
context) and the buckets with a possible match are fetched.
The **Layered** option retains source clustering and expanded proof cards; selecting
**Focus here** expands complete AND-premises and alternative (OR) applications.
Network positions are deterministic and computed at static-build time, with no
browser force animation.
For a continuous investigation, select a proposition in the global network and
choose **Trace support**. The same graph shows one layer of alternative supporting
inferences (OR), each with all its required premises (AND); **Support depth**
expands further layers. **P versus ¬P** then opens the signed opposition view
around the selected proposition without leaving `/graph`. **Back to support**
restores the proof depth and selection, and **Return to overview** restores the
original filters, selected context and viewport. These mode transitions create
browser-history entries; depth, filtering and pan/zoom edits update the current
entry. Both return bookmarks are serialized in the shareable URL without nesting
another graph implementation. A result-checked inference uses solid ordinary
premise/conclusion connections (with assumptions distinguished separately);
an inference without a checked result is muted and dashed. Recorded research
relations remain purple dashed non-proof links, recorded denials are red opposition
links between actual propositions, and an unrecorded hypothetical ¬P is a dashed
red presentation node, never a corpus proposition or a verified refutation.
Select a statement to bring its obligations to the top, or select an obligation to
locate its statement and inspect the exact blocker. From a dot or queue item,
the linked premise dossier exposes previous attempts, missing bridges, source
interpretations and route contribution without changing closure status. Switch to **Selected goal
frontier** to restrict obligations to route-aware dependencies of that proposition;
**Global frontier** restores the full queue. Focus views retain a return link with
the previous viewport, filters, expansions and selection in the URL.

The graph uses the same Python report as the state pages, including the distinction
between closed conditional consequences and established statements. Its research
obligations are a derived projection, keyed by kind and existing corpus IDs. They
are not a new canonical queue: `/candidates` remains the source-range workflow.
Knowledge obligations cover open derivations, bare evidence, alternatives and
objections. Exploration obligations come from recorded competing readings and
source-range candidates; absence of such records never means an area is complete.
Ranking uses manual URL pins, root reachability and argument counts, with selected-node
relevance breaking ties. No expected effort, research value or certainty is invented.

Run `bun run --cwd apps/corpus-explorer test:browser` after a normal explorer build
for the deterministic Chromium journey over the real static export. CI installs
the browser and runs this path before the Pages build. The browser test allocates
its own local port and checks desktop keyboard and mobile touch selection, settled
positions, network/layered comparisons, graph/queue synchronization, goal/global switching,
URL reload, expansion, viewport restoration and mobile overflow. The unit fixtures
call Python's actual frontier computation for grounded and ungrounded reciprocal
cycles, shared dependencies and transcription closure.

## Re-rooted argument trees

`/tree?id=<statement-uuid>` (`/formal-logos/tree/?id=…` on Pages, #1674) draws
the argument graph with any proposition as the root, from `truth --json tree`
(truth/README.md, `tree`). The selected proposition sits in the middle; the
arguments concluding it are OR alternatives below it, each with its premises as
one AND bundle, and the arguments using it lead up to their conclusions.
Strength orders are dashed, cycle edges dotted; truncation markers show the
arguments a depth or budget limit left out. Each node shows the CLI's status
(established, closed, open, bare) and each argument whether its result is
verified, a transcription or missing. Clicking a proposition re-roots the view
on it. A side panel lists the definitions (sense labels, Lean declaration,
formal status once #1673 provides it, otherwise "not yet computed" or "no
Lean") and disambiguations of every proposition in view. Statement and dossier
pages link to it. The page only renders CLI JSON and computes no status.

**What is prebuilt.** The build runs one batch, `truth tree --out-dir DIR
--down 3 --up 3 --budget 80 ID...`, for the case root, the premises of every
argument concluding it and each route's open leaves (107 statements; `src/lib/argument-tree-data.ts`),
and serves each file as `tree-data/<uuid>.json`. Other propositions show the
command that generates their tree locally (`target/release/truth tree <id>`,
with `--json` for this page's data). Numbers on the corpus of 2026-11-15:
the batch computes the trees of all 4,587 statements in about 35 s, but they
are 654 MB of JSON at the CLI defaults and still 202 MB at budget 60, while the
Pages artifact is already about 1 GB. The prebuilt set is 29 MB (4.6 MB
compressed). Widening it is a one-line change to `staticTreeIds`.

Affected checks: `bun test apps/corpus-explorer/src/lib/argument-tree.test.ts`,
and after the build `bun --cwd apps/corpus-explorer test tests/tree.browser.test.ts`,
repeated with `GITHUB_PAGES=true` and `TEST_BASE_PATH=/formal-logos`.

## Per-proposition research progress

`/progress` (or `/formal-logos/progress/` on Pages) searches proposition text,
argument labels/IDs and linked sense definitions. Its closure filter uses the
canonical dossier establishment flag. Each match opens
`/dossiers/<statement-uuid>#research-comparison`, also linked from statement pages.
The comparison keeps support bundles separate from establishment and lists scoped
refutations with exact result/theorem links and unestablished conditions. Existing
configuration pages retain checked exclusion/model-witness statuses only when
built with the existing verified configuration input; registrations stay
`verification required`. Frame/domain/identity settings remain visible.

Sense rows cover only linked disambiguations and recorded rivals. Without an explicit result `research_comparisons` mapping, cells remain
untested, including when a nearby theorem or successful attempt exists. Coverage
and exclusivity are not inferred. No global completion percentage is computed.
Persist research in existing disambiguations, configuration specs and attempts;
include exact gaps and next steps in attempt summaries/blockers. Dossiers expose
those records and their evidence links; no progress registry needs updating.

Affected checks: `bun run --cwd apps/corpus-explorer typecheck`,
`bun test apps/corpus-explorer/src/lib/research-progress.test.ts`, and after
`bun run --cwd apps/corpus-explorer build`, run
`bun --cwd apps/corpus-explorer test tests/progress.browser.test.ts`.
Repeat the build with `GITHUB_PAGES=true` and the browser check with
`TEST_BASE_PATH=/formal-logos` to exercise Pages links.

### Recording a checked sense/rival comparison

The existing batch generator accepts `[[argument.research_comparisons]]` under
its owning argument. This produces an optional `research_comparisons` array on
that argument's result. It annotates the result's exact theorem, never adds a
closure rule. `truth check` validates references and required scope fields.
Use statement/definition handles in specs; generated records contain UUIDs.

```toml
[[argument.research_comparisons]]
target_statement_id = "<existing target statement handle>"
rival_statement_id = "<existing rival statement handle>"
sense_definition_id = "<existing sense definition handle>"
outcome = "excluded" # or model-witnessed, unresolved, untested
conditions = "Exact theorem hypotheses, including any internal EM/RootFacts inputs"
scope = "Same profile, world, witness, domain, frame and interpretation"
coverage = "Explicit finite constructors covered; coverage premise if any"
exclusivity = "How this use selects one constructor; premise if any"
next_step = "Next unanswered discriminating question"
# witness = "Exact populated model and certificate scope" # required for model-witnessed
# gap = "Exact missing bridge" # required for unresolved
```

Record one cell per selected sense/rival pair. The owning result must actually
certify the advertised outcome; reference validation cannot establish that semantic
correspondence. Apply the claim/type self-sweep and existing Comparator/NanoDa gates.
A conditional equivalence classification may annotate exclusions, but a compatible
cell requires its populated witness, not just the absence of an exclusion.
These annotations never infer that their hypotheses or the root are true.
