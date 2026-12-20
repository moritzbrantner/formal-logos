---
date: 2026-12-15
where: "owner decision, 2026-12-15 (`docs/corpus-model.md`, Freeze of the floor vocabulary; AGENTS.md, Lean first and encode first)"
---
**The floor vocabulary is frozen.** What `TruthCore/Floor` already declares, and what its definition and statement records already say, changes only by an appended entry in `corpus/floor-amendments.json` that gives the reason and names the committed review of the PR; `scripts/floor_freeze.py check --base` fails any other change, in preflight and in CI. New senses, statements and theorems are added freely beside the old ones. Reason: later work is to be stated in this vocabulary, and "senses are append-only" was a rule kept by review alone, so an agent could change a primitive's meaning together with its record and pass every gate. The check compares text and is no finding about meaning; the independent review of every PR that adds or touches a sense stays.
