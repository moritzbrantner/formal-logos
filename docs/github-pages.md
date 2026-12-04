# GitHub Pages

`apps/corpus-explorer` is a static Next.js export and is deployed by `.github/workflows/pages.yml` on every push to `main`. It is the one public site: the **Worldview Explorer** (#2220) and the record pages its evidence links lead to. The legacy research views (the `/graph` frontier network, `/forest`, `/tree`, `/atlas`, `/guide/classical-god`, `/state`, `/next`, `/progress`, `/skeleton`, `/modal`, `/objective-truth`, `/comparisons` and `/candidates`) were retired in #2236; the corpus, Lean, the `truth` CLI and every research record they displayed are unchanged. The site shows the commit it was built from, the commit time and the build time in the footer.

## What the site shows

Primary navigation lists the Worldview Explorer's modes (propositions, arguments, your answers, lexicon); follow-up modes (#2230, #2235, #2252) join it when they ship. **Reference** holds the record indexes.

- `/` — the **Worldview Explorer** (#2220): one recommended proposition at a time, from the statements on routes that reach the root (premises only; intermediate conclusions arrive as consequences). The upper part shows the proposition, its linked senses (quoted from their definition records), why it is shown, its recorded support and rivals, and links to its statement, dossier and Lean declaration; the lower part holds Accept, Reject and Skip (buttons, ←/→/S keys, or a horizontal swipe; vertical scrolling and links never decide). Answers are saved on the device in the local belief profile that `/answers` also reads. After each answer the page reports only the change in what follows: **Follows (checked)** when one Lean-checked result has all its premises accepted explicitly, **Candidate — not checked** when a conclusion is reached only by chaining recorded arguments through matching statement IDs (owner answer #2220.Q3). Both appear as toasts and in the session's consequence history; withdrawn support is shown as "No longer follows". A certified incompatible core or a collision with a rejected statement pauses the deck for an explicit repair (withdraw an answer, clear a rejection, cancel, or keep the conflict flagged). The recommendation is deterministic and the same for everyone with the same answers: a premise that completes a checked route first, then one that advances a route, then entry points by how many checked routes use them; skipped cards come last. It is navigation, not a ranking of truth. Card details load from static JSON buckets under `/deck-data/` (`src/lib/worldview-deck-data.ts`); the logic is `src/lib/worldview-deck.ts`. Visual direction B ("Instrument", owner pick #2220.Q4) with the OFL fonts Inter and JetBrains Mono from npm (#2220.Q5).
- `/arguments` — **argument mode** (#2233): a catalogue of the recorded checked routes (an argument with a Lean result and ordinary premises) whose conclusion is on a route to the root, grouped by conclusion, searchable by label, conclusion or id and filterable by topic (the Lean module area of the result); by default it shows the routes to God's existence (the current research focus). Opening a route (`/arguments?a=<ARGUMENT-ID>`, with `view=tree|summary`, the premise `p` and the `trail` of routes the visitor came from in the URL) shows its conclusion, recorded explanation, Lean results and three views. The **guided walkthrough** shows one direct premise at a time on the deck's informed-decision screen (senses, support, rivals, statement/dossier/Lean links) with Accept, Reject and Skip (buttons or ←/→/S); it starts at the premises the visitor has neither decided nor derived, does not re-ask decided ones, keeps skipped ones for later, and links the checked routes to the premise so the visitor can explore them and return. The **premise tree** expands each premise into its supporting checked routes (OR) and their premises (AND), recursively on request, marking shared premises and cycles (a cycle is not expanded again); expansion is kept for the session. **Where you stand** lists the met, rejected, conflicting and unresolved premises, the route's status and the conclusion's conditional status (computed with the same scenario walk as the deck), the other recorded routes to the same conclusion with their additional assumptions and whether they list a rejected premise directly (a transitive dependency is not determined), and lets the visitor accept or reject the conclusion independently. Every premise and route carries its **standing** from the corpus: *established* (the frontier's established statements), *conditionally supported by a substantive derivation*, *connected only* or *planned* (the best standing of a verified result concluding it, from `truth orphans --standings`), else *open premise*; standings are report categories, not warrant. Answers are the shared belief profile; **review history** (viewed, skipped) is a separate record on the device (`formal-logos:review-history:v1`), written when a premise's or a deck card's full screen is shown, never from lists, the tree or toasts. Data: one shared file `/walkthrough-data/arguments.json` and premise-detail buckets `/walkthrough-data/details-<n>.json` (`src/lib/walkthrough-data.ts`); the logic is `src/lib/walkthrough.ts`; the proposition screen and the conflict review are shared with the deck (`src/app/proposition-review.tsx`).
- `/answers` — **your answers**: the saved belief profile as one recursively expandable single-goal AND/OR tree (moved from `/forest/assumptions`, #2236). Each answer can be revised or withdrawn there (True/False toggles), with unsaved shareable previews and reviews of certified incompatible cores. Search keeps exact text/ID matches first, then prioritizes propositions near the focused goal and premises that could complete a recorded result route. Arguments show satisfied, unresolved and denied premises and are ordered by current readiness and recorded evidence; derived implications appear nearest the focused goal first. None of these display rankings changes corpus statuses, verification, or conflict certificates.
- `/lexicon`, `/lexicon/<ID>`, `/disambiguations`, `/disambiguations/<ID>` — precise term inspection (#2364): lexicon entries, every disambiguation with its resolution and senses, and the records that use them.
- `/definitions` and `/definitions/<DEF-ID>` — the terms (#204): every disambiguation with its resolution, and each definition with its basis, source claims or stipulation note, Lean declaration and the records that use it. Statement, claim and result pages show the senses they depend on; a result page collects them from the argument, its conclusion and its premises.
- `/statements/<ID>` — one statement: where it stands, what establishes it, its source witnesses (stating claims and `supports` relations), the arguments that use it, its relations, and its Lean declaration with a link to the source line.
- `/dossiers/<ID>` — one premise dossier: source readings, definitions, competing interpretations, attempts and blockers, and root-route contribution, all derived from the canonical records.
- `/results/<ID>` — one result: verified derivation or transcription, conclusion and premises with their status, the advertised theorem as frozen in the Challenge module, the Comparator configuration (permitted axioms, NanoDa), and the proof projection.
- `/attempts/<ID>` — one research attempt, linked from its dossier.
- `/configurations/<ID>` — one registered configuration case with its producer-certified outcomes and exact certificates, linked from dossiers' scoped assumption comparisons.
- `/case/god-exists`, `/case/god-exists/premises/<ID>`, `/case/god-exists/arguments/<ID>` — the generated current-case view of the God-existence stage (`AGENTS.md`, "Current research focus"): reviewed provisional judgments beside formal status, per premise and per argument.
- `/claims`, `/sources` — the source readings and their witnesses.

A missing page renders `404.html`. For an old URL of a retired view it says so and links the nearest current page (`src/lib/retired-routes.ts`): `/forest/assumptions` forwards to `/answers` with its query, a view centred on a statement (`/tree?id=…`, `/graph?node=…`) links that statement's page, and any other retired view links the home page. No retired page is kept to serve these.

The statement, result and dossier pages and the deck take every status from `truth frontier --json` (`truth/README.md`). Reports are cached per root at build time (`src/lib/site-state.ts`, through `src/lib/truth-cli.ts`), so the build needs Cargo: it runs `cargo build --locked --release -p truth` once per process (an incremental no-op when current), or uses the binary named by `TRUTH_CLI` without rebuilding or validating its freshness. The override must point to a current compatible executable (an absolute path avoids working-directory ambiguity). Restart the process after changing CLI sources; build-time report caches are not live views. The explorer does not re-implement the closure rules, statuses, floor criteria, stages or dependent walks on any page (#507); it reads them from the report (`docs/corpus-model.md`). A self_evident marking shows its basis, whether the criterion holds and its recorded disagreement on the statement page. The report's `closed_statements` gives the rule that closes each statement (`proved`, `self_evident`, `alternatives_refuted`, `via_transcription`). Its `established_statements` lists the statements reached from self-evident or defended statements through verified results only. A statement can be closed (off the frontier) without being established: the skeleton proves the root from open premises. Lean declarations are located by a textual scan of `TruthCore/` (`src/lib/lean-source.ts`), including indented declarations and namespace boundaries; snippets retain source indentation and line numbers. This index locates text and does not verify Lean syntax or proof meaning.

## Setup

The Pages build sets `GITHUB_PAGES=true`, which configures the app's `basePath` as `/formal-logos` for the project-site URL. The root Turborepo build declares this variable as a hashed task input, so normal and Pages builds cannot restore each other's output. Local and ordinary CI builds keep the root base path.

GitHub requires the repository's Pages publishing source to be set to **GitHub Actions** once in **Settings → Pages**. The normal `GITHUB_TOKEN` cannot enable Pages for a repository that has never had Pages enabled.

The deployment workflow uploads `apps/corpus-explorer/out` with `actions/upload-pages-artifact` and deploys it with `actions/deploy-pages`. When GitHub Actions cannot start (for example because of an Actions budget), nothing deploys and the site stays at its last build; the commit shown on the site makes that visible.

## Size budget

`bun run build` prunes the export files no client requests, and `bun run --cwd apps/corpus-explorer export-budget` reports the compressed and raw size of `out/` by route family and fails above the budget (`apps/corpus-explorer/scripts/export-size.ts`, #2364). The Pages workflow and the Pages-path browser job run it on every build.

## Checks

Run `bun run --cwd apps/corpus-explorer typecheck`, `lint` and `test` (unit tests, which call the `truth` CLI), then after `bun run build` the browser tests over the real static export: `bun run --cwd apps/corpus-explorer test:browser`. Repeat the build with `GITHUB_PAGES=true` and the browser tests with `TEST_BASE_PATH=/formal-logos` to exercise the Pages base path; CI runs both legs (`.github/actions/explorer-browser`). `tests/worldview.browser.test.ts` covers the deck (buttons, keys, swipe, scroll safety, toasts, reload, mobile) and writes desktop/mobile screenshots when `DECK_SCREENSHOT_DIR` is set; `tests/answers.browser.test.ts` covers the answers page (`ANSWERS_SCREENSHOTS`); `tests/walkthrough.browser.test.ts` covers argument mode (catalogue, guided answers by button and keyboard, skip versus decision, revisit and withdrawal, persistence, summary with alternatives, the tree by keyboard, mobile; screenshots with `WALK_SCREENSHOT_DIR`); the other browser tests cover the record pages.

## Recording a checked sense/rival comparison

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
