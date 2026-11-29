---
date: 2026-11-29
where: "owner decision on the #2266 review, 2026-11-29 (retire and append)"
---
**Misregistered Senses.** Issue #2266 found that sense `_2` of
`WELL_FOUNDEDNESS_OF_THE_SELECTED_RELATION` named `ActualRoot`, a root
predicate. That is a meaning, but of the terms that contrast kinds of root, not
of well-foundedness; the record's resolution meant whole-carrier
well-foundedness there. Neither retirement category fitted: `not_a_meaning`
requires a Type-valued declaration, and `duplicate_of` requires the
declaration of another active sense of the same record. The first repair
re-pointed the sense's uuid to a new definition. Review found that this
changes what a stable uuid means and removes mixings without the ratchet
listing them.

The owner decided: **retire and append; never re-point a sense uuid to a
different definition.** A third retirement category, `misregistered`, records
an entry naming a meaning of another term registered here by mistake. It needs
a `reason` and a `reference` to an issue or decision entry, like every
retirement. It may name a Prop-valued declaration. Its guard is that the
definition must still be an active sense of at least one other term, which
`truth check` verifies, so the meaning stays under the mixing rule there. The
Type-valued guard for `not_a_meaning` is unchanged. `truth senses ratchet
--base` and `truth senses report` list each `misregistered` retirement with
the arguments it would mix if active, as for the other categories. The meaning
the entry was meant to carry is appended as a new sense with the next index.
The first use retires `WELL_FOUNDEDNESS_OF_THE_SELECTED_RELATION_2` and
appends `_3`, `SelectedRelationWF.WholeCarrierGroundingWF`. A follow-up issue
covers the same pattern in `WELL_FOUNDEDNESS_AND_ANTI_BRUTE_ROOT_2`.
