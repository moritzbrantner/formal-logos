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

**Declaration-only re-points (coordinator clarification, consistent with the
owner decision above; not a new owner approval; #2292).** A sense's
`lean_declaration` may be changed without retirement only when the sense keeps
the same `definition_id`, the definition's meaning for that sense is unchanged,
and the old declaration was a faithful-meaning error (too generic, or the wrong
constant). The new declaration must state that same meaning, with Lean lemmas
relating it to the old declaration and to the senses it was confused with. A
definition record that bundled several notions may be split so that it keeps
only the notion the sense names, provided every other notion gets its own record
and every statement, argument and inference is relinked by its type's reach. A
change that alters what the sense means, as opposed to how it is declared, is
never a re-point: retire the sense and append a new one. Every declaration-only
re-point cites an issue or decision entry in the definition's note and the
disambiguation's resolution, records any statements that no longer reach the
sense as residue with a follow-up, and is listed with its old and new
declarations and the arguments whose mixing it removes, as a retirement is.
Until `truth senses ratchet --base` and `truth senses report` list re-points
(#2297), the PR body and this entry list them by hand. Precedents: #2222, #2242,
#2292.

The #2292 re-point: `WELL_FOUNDEDNESS_AND_ANTI_BRUTE_ROOT_1` (sense 9232f675,
definition c86cc1d1, "ground-ancestor of a thinker") moved from the generic
`CogitoNecessaryConcrete.GroundAncestor`, which names no thinker and on which
`SelectedAncestry.Cone` is built, to `GlobalGroundingScope.ThinkerGroundAncestor`.
It removes 24 allowlisted sense items (_1 with _3) in 12 cone-scoped arguments:
e4914083, 95c5d052, a6291e49, f494d1b9, e191ba3d, 4db4a0ca, cdddec73, 3886c4ba,
8cf1e7bd, 850b2339, 1375ca5f and d36057d6. Residue: the thinker-local
vocabulary states the scope inline, so no statement reaches _1 yet (#2296).
