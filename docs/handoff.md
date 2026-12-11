# Current handoff

Updated 2026-12-11 on `main` at `d4bff9568`, plus the open curation PRs named below.

This file is the one current handoff ([AGENTS.md](../AGENTS.md#concise-reporting-and-persistence)). The coordinator alone edits it: in the PR that changes the state it describes, or in a short PR of its own at the end of a session. Workers return a delta to the coordinator and do not edit it. It links to the evidence and does not copy it. For the state of one statement, run `truth synthesis`, `truth brief` and `truth reviews`; this file does not track statements.

If the date above is more than a few days behind `git log`, treat every item as possibly stale and check the linked issue or PR before acting on it.

## Focus

The existence of God and the explicit bridges to divine attributes ([AGENTS.md, Current research focus](../AGENTS.md#current-research-focus)). Lane B (history, New Testament) is paused.

## Research programs

- **Can a simple necessary foundation be impersonal? ([#2145](https://github.com/moritzbrantner/formal-logos/issues/2145))** The detailed state per destination (divine intellect, will, pure perfections) is the [coordinator handoff of 2026-12-10](https://github.com/moritzbrantner/formal-logos/issues/2145#issuecomment-7591682337), baseline `64012e770`. No program PR is open. Vertical work on the cognition family is paused there after about ten angles that did not discriminate. The next lanes are ranked in that comment and **wait for the owner to pick one; do not start one unasked**: (1) the abstract value principle as sole foundation, (2) bare possibility without value ranking, (3) the Plotinian root as object of desire, (4) a will-recognition bridge, (5) purity consolidation.
- **God-existence checkpoints (epic [#143](https://github.com/moritzbrantner/formal-logos/issues/143)).** The [handoff of 2026-12-05](https://github.com/moritzbrantner/formal-logos/issues/143#issuecomment-7436193963), baseline `4b79d31c1`, names the open discriminators for the borrowing premise (#2316), the contingent-proposition PSR (#2315), the mixed-supply route (#1724) and the assent test (#1732). The follow-ups it lists as pending (#2392–#2398) have since merged through #2397 and #2402. No newer handoff exists for these questions.

## Coherence and tooling

- Merged since 2026-12-09: the lexicon gate on changed prose (#2417), no new debt and the scout's rule (#2425), committed reviews and `truth reviews` (#2429), the definitional-refutations audit (#2418, #2427), rivals in the corpus's own senses (#2430).
- Open: the advisory reuse check ([#2436](https://github.com/moritzbrantner/formal-logos/pull/2436)) and the TruthLogic library target ([#2437](https://github.com/moritzbrantner/formal-logos/pull/2437)).
- Repository curation, 2026-12-11: the docs map (#2439) is merged. Open: logic first as the standing default ([#2440](https://github.com/moritzbrantner/formal-logos/pull/2440)), script cleanup and preflight gates ([#2441](https://github.com/moritzbrantner/formal-logos/pull/2441)), `AGENTS.md` ordered by topic ([#2442](https://github.com/moritzbrantner/formal-logos/pull/2442)). In progress: shorter, statement-first output for `truth dossier`, `brief` and `context` with one id resolver; classing agent skill files as documentation for the CI impact plan. Shelved: moving the remaining top-level research notes out of `docs/` (blocked by the lexicon, attribution and bundle-audit gates and by Lean comments that cite the paths; an unmerged gate change exists on a local branch).

## Waiting for the owner

- Which #2145 lane to start.
- Whether the reuse check (#2436) becomes blocking; it stays advisory for now.
- Whether to delete four documented scripts that no code calls: `reconcile_worker_report.py`, `attempt_deliveries.py`, `discover_conjecture.py`, `bridge_trial.py`.

## Next step

Land the open curation PRs, then ask the owner which #2145 lane to start.
