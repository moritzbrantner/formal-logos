---
date: 2026-11-28
where: "owner approval on #1376, 2026-11-28 (worker proposal; approved with governance)"
---
**Retired Senses.** The owner's #1233 refinement program makes sense
identities stable: a sense's uuid never changes and its `TERM_n` label is
never renumbered, and new senses are only appended. Issue #1376 found a sense
registered by mistake. `EXISTENCE_OF_EPISTEMIC_REASONS_THIN_ENCODING_1` named
`EpistemicReasonDefinitionFork.Frame`, the shared dictionary type in which all
the meanings of "there are epistemic reasons" are stated, not one of those
meanings. Every statement of that family links the dictionary's definition,
so the checker demanded bridges between the dictionary and each meaning. The
schema had no way to correct a sense without deleting or repurposing it.

This decision **qualifies the #1233 stable, append-only rule. The owner approved it on 2026-11-28 ("Approve with governance"): every future retirement is governed like allowlist growth and must cite an issue or decision.** A sense entry may carry
`"retired": {"category", "reason", "reference"[, "duplicate_of"]}`. The
entry keeps its uuid, label, definition and declaration, and its label stays
reserved. Nothing is deleted or renumbered, and a new sense still takes the
next index. A retired entry is no longer a sense of its term: linking its
definition is not a use of the term, and no `term_senses`, `sense_bridges`,
spec or parameter tag may name it. The category is `not_a_meaning` (the entry
names no meaning of the term) or `duplicate_of` (another active sense of the
same record, named in `duplicate_of`, already carries the meaning). The
reference must cite an issue (`#NNNN`) or a decision entry. A retirement acts
like an exemption from the mixing rule, so it is governed like allowlist
growth. `truth senses ratchet --base` lists every sense retired since the
base, with the arguments that would mix senses if it were active, and fails
when the reference does not hold. `truth senses report` lists each retirement
with the same arguments. Retirement corrects a classification. It is not a
way to silence a real passage between meanings, which still needs a bridge
premise. The first retirement is the `Frame` sense above (#1376).
