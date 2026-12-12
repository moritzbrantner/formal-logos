# Can different actual roots take turns?

Analyst argument for `d516423a` and `022a9a8e`, 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Causality/RootPanel.lean) ·
[Proofs](../../TruthCore/Results/Causality/RootPanel/Solution.lean) ·
[Records](../../specs/root-panel.toml) · Attempt `8e1b0966`.

## The conditional answer

Use [the replacement argument](root-replacement.md)'s rigid candidates,
fixed criterion of concreteness and world-relative existence and grounding.
An actual root is concrete, exists here and has no concrete ground here
among those present. Elsewhere we ask only whether that same individual
exists. It can acquire a ground.

Let the base world access itself (`2b20b5af`). Assume that any two
accessible concrete populations admit an accessible population contained
in both (`09e9333a` on `ConcretePresence`). It can be empty, and it can
omit individuals common to both. This condition makes no assertion about
time, causation or the preservation of particular grounds.

* **Subtraction** follows without a size bound (`82f2ced3`). Combine an
  accessible absence with actuality. The result still lacks the individual
  and has no newcomer. This supplies `022a9a8e` to the earlier argument
  `68b83e12` when its uniqueness and other inputs are available.
  The earlier implication `ff98100c` now also gives finite avoidance
  (`c456e691`) from these modal assumptions without first assuming
  finite avoidance. This adds a route independent of the compactness
  step in `bee6a6e8`. It provides no further reason for amalgamation.
* **Without uniqueness**, ask for a finite list of actual roots such that
  every accessible population with no newcomer includes at least one of
  them (`3762c19d`). Combining any alternative with actuality shows the
  list meets that alternative too. Apply
  [finite hitting](finite-hitting-561.md) to the actual roots present
  at accessible worlds. If each listed root could be absent, their
  absences could be combined, defeating the list. Thus some actual root
  exists throughout (`8bb2e3f6`). Conversely it alone would do (`bbb1099d`).
* **One possible bound** (`875f183b`) suffices if populations with no
  newcomer have local roots (`a2f4b6f0`) and their local roots are actual
  roots (`bba0b10d`). Suppose only finitely many of the actual roots are
  present at one accessible world. Every accessible population includes
  an actual root by combining it with actuality and applying supply and
  reflection. Combining it with the bounded population now shows that
  the latter's actual roots form a suitable list (`adca4b2c`).

The adapter `project` transfers amalgamation to actual roots by their
concreteness. The universal frame in `hitting_deRe`, `oneFinite_hitting`
and `survivor` merely indexes all successors of this one base. No
accessibility between them in the original frame follows or is assumed.
These applications use classical mathematics. Subtraction is constructive.

## What the rivals retain

Control `18e7495b` varies the assumptions. All its candidates are concrete.
The causal field is empty throughout. The selected ground relation is empty
in the first three models, so every present individual is a local root.
The fourth checks a case with dependents. These tables test the
proposed inference. Their populations are stipulated.

| Population policy | What can be jointly omitted? | What sustains occupancy? |
| --- | --- | --- |
| At world n every natural number from n onward exists | Every finite list, by passing its largest entry | Each tail has a first member. No actual root is present throughout. |
| Both roots here, either alone elsewhere | Each separately. Combining the two absences would require an empty population. | The admissible populations always retain one. Even subtraction holds. |
| Only the other singleton world is accessible | The actual occupant disappears only with a newcomer. | Amalgamation holds for the sole accessible pair. The list condition is vacuous because every accessible population has a newcomer. |
| Infinitely many left-hand roots here and right-hand dependents everywhere | All left-hand roots except zero together | Zero grounds all the right-hand individuals at both worlds. The second world contains just one actual root amid infinitely many dependents. |

Under reflexivity, amalgamation, supply and reflection, `bbb1099d`
gives the precise cost of denying a necessary actual root. Infinitely
many worlds must be accessible. Infinitely many actual roots must exist
in **each**. Every finite list of actual roots can be absent together
and none meets every accessible population. No accessible population
lacks them all. These are formal commitments. The tail construction
shows their compatibility within this interpretation.

## Provisional assessment

Reflexivity has direct warrant if the alternatives include every
metaphysically possible history and actuality is possible. The argument
for combining absences is strongest when removing optional additions to
a sufficient basis. There the retained basis explains why no compensating
individual must arrive. A requirement that some source fill a role,
with different sufficient occupants, blocks extending this reason to
the sources themselves. With two such occupants, separate removal can
preserve the requirement while joint removal violates it. Both accounts
can explain why particular additions prove dispensable. This observation
does little to distinguish them.

For supply, [`actualRootExists`](../../TruthCore/Causality/NecessaryRootFork.lean#L105)
gives a local root from excluded middle, a nonempty concrete population
and well-founded grounding among its members. Extending those last two
conditions to all the relevant worlds remains open. Reflection asks more. It gains support where
a surviving dependent needs that particular ground for its existence
and still receives support from it there. The dependent surviving alone
in `a2d34789` shows where the argument stops if this condition is relaxed.
Whether an ordinary dependence on an origin warrants this stronger
existential requirement remains open.

I give the finite list little extra weight as a direct argument under
amalgamation, given the equivalence. The one-world bound offers a more
specific test. A finite set of indispensable tasks would support it
if an admissible realization has finitely many bearers for each task
and simultaneously omits all actual roots outside those bearers. Counting
tasks alone leaves both points open. The tail rival instead treats
continued occupancy under every finite deletion as basic and excludes
the empty limit. Infinity alone gives no reason to reject it. I would
revise this assessment given an independent account of why an admissible
minimal constitution bounds surviving actual roots or why the empty
limit must be admitted. Even a necessary actual root leaves its identity
with a common source and the divine attributes to further arguments.
