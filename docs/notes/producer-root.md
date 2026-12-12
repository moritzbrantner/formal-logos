# Which necessary individual is an actual root?

Analyst argument, 2026-12-11. Attribution deferred.
[Lean vocabulary](../../TruthCore/Explanation/ProducerRoot.lean) ·
[Proofs](../../TruthCore/Results/Explanation/ProducerRoot/Solution.lean) ·
[Argument records](../../specs/producer-root.toml) ·
[Attempt](../../corpus/attempts/a7fcbc49-59cb-4a63-9fa6-1756045faed9.json).

## From existence to the absence of an actual ground

The [producer argument](abstract-value-foundation.md) reaches a necessary
concretum (`b19ffd92`). Its conclusion forgets how far back in the reasons
that individual lies. An arbitrary witness can still have an actual concrete
ground. The question is whether at least one necessary individual has none,
even if contingent individuals can support necessary ones.

`actualRoot` (`11ee2bdc`) takes the producer argument's same six inputs.
It adds one open correspondence (`2aa97789`). If an actual necessary
concretum has an actual concrete ground, some such ground must have its
existence linked by a nonempty path of reasons to that of the concretum.
The reason arrows run from reason to explained fact at the selected world.
A path can pass through an exercise. No individual arrow need cover the
entire path.

| Input | Scope and role |
| --- | --- |
| `dfee0762` | Each existence fact agrees with existence of its bearer at each world |
| `b0a92232` | Global factivity and well-foundedness of reasons at the selected world |
| `769f6038` | Each contingent existence fact here has a reason here that entails it throughout the accessible worlds |
| `9fbbce8d` | A contingent reason for existence here, itself no existence fact, has a producer's existence among its reasons and that producer causes the target's esse |
| `82eeeb3c` | All causes of esse satisfy the concrete predicate |
| `ef6ba28b` | At least one existence fact is contingent here |

Consider true existence facts that are contingent or have a concrete
bearer. Among them take a minimal one under paths of reasons. The contingent
starting fact ensures there is one. A contingent minimum would have a
contingent reason by `failure_transport`. If that reason is an existence
fact, it is already lower. Otherwise the producer premise and concreteness
of causes give a lower existence fact in two steps. Factivity supplies
truth here. Hence the minimum has a concrete bearer, and coherence and
classical reasoning give its existence at every accessible world. The
correspondence now excludes every actual concrete ground, since even one
would entail the existence of a lower fact in the same class. The conclusion
`d516423a` concerns the selected relation here. It allows other explanations.

The same supplied predicate is used throughout. The older paraphrase of
`82eeeb3c` appeals to causal capacity (CONCRETE_AND_ABSTRACT_5), which
would require a bridge from causing to having the capacity. The intended
interpretation here is CONCRETE_AND_ABSTRACT_6, existence in re. The proof
assumes the cause condition on the supplied predicate directly. A full
calibration still needs both directions. The open `2d9807a5` gives only
`InAct x esse → m.concrete x`. That direction alone cannot infer esse in re
from the concrete predicate. The later maximum argument obtains act at esse
from existence at w via `0436de86`.

## What changes if a contingent supporter is allowed?

`pathControls` (`ce62fd68`, `8978549c`) uses the same three concrete
individuals in two profiles with universal access. The individuals t0
and t2 exist in both worlds. The individual t1 exists only at world false.
There, t0 causes t1's esse. The order of explanation is t0's existence,
a further contingent fact, t1's existence and t2's existence, each explaining
the next. The further fact and t1's existence coincide in truth across the
worlds but have different identities. The reason relation at true is empty.

| At false | First profile | Second profile |
| --- | --- | --- |
| Selected ground edges | t1 → t2 | t1 → t2 and t1 → t0 |
| Producer inputs, well-founded actual grounding, `df42581f` | Hold | Hold |
| Ban on contingent support of a necessary concretum | Fails | Fails |
| Correspondence `2aa97789` | Holds | Fails |
| Necessary actual root `d516423a` | Exists | Absent |

In both profiles t1 supports a necessary individual. In the second the
additional ground edge points back against the reason order. Treating
that edge as sufficient to impose a path from t1's existence to t0's would
make a circle of reasons. This tests the price of allowing independent
relations. It offers no evidence for the metaphysical possibility of either
profile. The controls deliberately leave the production of t1 by t0
outside the selected grounding relation. They therefore do not witness
the further correspondence `cb1cdea9` used for uniqueness and naming.

The omission search for `hPath` could not translate the arena's truth
field. The evidence is the explicit second profile in `pathControls`.
The tactic sweep closed only the coverage step. The formal route gives
an alternative to `36c6b111`, which uses well-founded actual grounding
and excludes actual contingent supporters of necessary individuals.
Here well-foundedness is imposed on reasons. Neither package is shown
to be globally weaker.

## Paths onward

Throughout this argument a maximum at esse is an individual in act at
esse with none greater there. This weak sense of maximality allows
incomparable individuals. It does not assert that the maximum outranks
every other individual.

- `underived` (`eda1c6b5`) extends the same root's exclusion of existing
  concrete supporters to every carrier world (`0bdcf366`) by coverage
  `df42581f`. Coverage can substitute a different actual supporter.
- `uniqueRoot` (`3bc87b92`) needs no such extension. Given excluded middle
  `ee4ab504`, existence to act `0436de86` and the grade principle at esse
  `e4e6b0cd`, the root supplies a maximum at esse. By the cause principle
  at esse `da09703b` and distinct esse cause to actual concrete ground
  `cb1cdea9`, a maximum distinct from any actual root would ground that
  root. Thus all actual roots coincide (`91b085c4`). This does not exclude
  other necessary individuals.
- `godExists` (`123c8c5d`) also starts from `d516423a` and uses the same
  five further premises. Any distinct simply prior individual would be an
  actual concrete ground by `86efed1a`. Hence the root is first. Every
  maximum is this root. Actuality to being `7067553d`, universal transfer
  `b26c10a0` and component exclusion `09c6d5f0` yield the remaining naming
  conditions via `reducedDescription`. The open full naming rule `1ec205ed`
  bridges GOD_1 to GOD_4. The proof applies it to that same individual.
  The naming calculation uses only its actual roothood, as supplied by
  `dc397705` for some witness. Starting from `d516423a` allows the same
  necessary witness to be used for uniqueness, coverage and naming.
  The conclusion `8626f8a5` states only `∃ x, IsGod x`. It retains neither
  existence at w nor NECESSARY_2 as a separate conjunct.
  The earlier helper `GradesAtBeingRoutes.godOfRootAtBeing` takes the
  genus cause principle in every respect. Here that principle and the
  grade premise are each restricted to esse. Universal transfer still
  concerns all perfections. None of these steps derives agency or the
  rule that identifies this description with God.

## Provisional assessment

The strongest case for the correspondence reads a present ground as a
sustaining contribution to the very existence being explained. If a
supplier's contribution explains the target's existence and that contribution
in turn calls on the supplier's existence as a reason, we have the two
edges required. This is most persuasive where one can identify the exercise
and both explanatory roles independently. The path condition even allows
other suppliers to be mere enabling conditions.

The strongest alternative distinguishes the fact that a supplier exists
from the exercise that supplies the target. Knowledge of the first can
leave entirely open whether the second occurs. An account on which only
the exercise enters the explanation can therefore resist using the
existence fact as an explanatory input, while still requiring that the
supplier exist. Mere insufficiency of the existence fact does not settle
this dispute, since reasons here need not suffice individually. For a
contingent exercise that is a reason for existence, the producer premise
already demands an existence reason from some producer. It does not identify
that producer with a selected actual ground. The two premises need distinct
justification.

I regard the correspondence as a live conditional option. The controls
show where its rejection matters, without favouring either account of
explanatory relevance. The inherited producer and grade premises and the
naming rule remain substantive burdens. The concrete predicate still
requires calibration to CONCRETE_AND_ABSTRACT_6. A discriminating next test
would identify, for a necessary individual with an independently specified
present ground, whether the same supplier's existence contributes a reason
to an exercise explaining its target's existence. Evidence of an enabling
condition alone would leave that application open.
