---
date: 2026-12-03
where: "owner decision on #2342, 2026-12-03 (option A)"
---
**Superseded Arguments.** A verified argument's Challenge is frozen
(invariant 12) and its theorem has a fixed list of hypotheses. Issue #2342
found a verified argument, NONLIMITING-CONCRETE-EXISTENCE (`15374d2f`), whose
proof passes from the frame box of an inclusion (NECESSARY_17) to the
necessity of one individual (NECESSARY_2) through excluded middle, with no
premise that can carry that passage as a sense bridge. Linking its premise
`fb7dac91` to NECESSARY_17 would make it mix senses, and no record could
repair it without editing the frozen theorem. The repository had no way to
replace a verified argument.

**The owner chose option A on 2026-12-03: a verified argument may be
superseded by a new one through a structured marker, governed like retired
senses.** The argument record adds `"superseded": {"by", "reason",
"reference"}`. The superseded argument, its result records and its frozen
Challenge stay as history and are never edited; `bind-check`, Comparator and
NanoDa keep verifying its theorem. Only the superseding argument counts: the
frontier, closure, route, orphans and connectivity computations leave the
superseded argument and its results out, `orphans` lists those results as
history (neither orphans nor support), and the one-sense-per-argument rule
skips the superseded argument. `truth check` requires a well-formed marker
whose reference cites an issue or an existing decision entry, a verified
superseded argument, a verified successor with the same conclusion statement,
and no cycle of `by` links. `truth senses ratchet --base` lists every
supersession since the base with its premise changes and fails when the
reference does not hold; it permits the successor to take over the
superseded argument's legacy allowlist entries unchanged (a transfer, listed
under the supersession), never new ones. A supersession is reviewed like
allowlist growth and is never progress. The first is `15374d2f`, superseded
by its recomposition with the derived NECESSARY_17 to NECESSARY_2 bridge
(#2342).
