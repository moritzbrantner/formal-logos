---
date: 2026-12-02
where: "owner decision on #2240 (Q1, option A), 2026-12-02"
---
**Being Univocity Term Label.** DISAMB-BEING (being as entity, `BEING_1`;
being as propositional truth, `BEING_2`) and DISAMB-BEING-UNIVOCITY (being
said univocally, `BEING_3`; said analogically, `BEING_4`) shared the term
label `BEING`. They are two different axes: what being is, and how "being"
is predicated. Because the mixing check treats every sense under one term
label as a rival reading of one word, five Fourth-Way arguments that read
being-as-entity on a univocal scale (d2728950, 930f418d, 528ccadd, 210019ee,
4723de84) were listed as passing between BEING readings, although no bridge
could honestly relate the two axes. Arguments that combine the two questions
could not be added at all.

The owner decided on **one governed exception to label stability (#1233)**.
The univocity record gets its own term label, `BEING_UNIVOCITY`. Its senses
are relabelled:

| Old label | New label | Sense uuid | Definition |
| --- | --- | --- | --- |
| `BEING_3` | `BEING_UNIVOCITY_1` | `112b76a5-41d9-4ab2-a880-67bc775df5bb` | `3c9fbe24` (univocal) |
| `BEING_4` | `BEING_UNIVOCITY_2` | `ddfab232-ced4-409a-8c31-fed523c2cc90` | `954583f0` (analogical) |

Uuids, definitions and meanings are unchanged, so every `term_senses`,
`sense_bridges` and allowlist reference keeps working. `BEING_3` and
`BEING_4` are **permanently reserved**. They are never reissued under
`BEING`, and a new sense of DISAMB-BEING takes `BEING_5`. This reservation is policy, not machine-checked (`truth check` enforces unique labels per term, and `scripts/sense_index.py migrate` takes the next index), so DISAMB-BEING's resolution repeats it where an agent adding a BEING sense looks. Earlier text that
still says `BEING_3` or `BEING_4` (attempt records and other historical
evidence, which are not rewritten) means the senses in the table above.

Tags in live labels, notes and prose were swept to the new labels, as #2221
did. The five arguments drop their BEING allowlist entries. They stay
allowlisted for their separate MAXIMAL {_2, _6} mixing (maximal versus
strictly greatest), which needs its own bridge and is ordinary agent work.

This entry is the only exception. The stable, append-only rule for sense
labels otherwise stands. A future relabel needs its own owner decision.
