# Does dropping necessity help the investigator?

**It can make the argument easier to accept. On fixed evidence it gives
no extra reason to believe the conclusion.** I would suspend on this
route alone. The extra interpretations that can help the argument assign
the name to a source that can be absent. That is precisely where a
classical identification needs a defense.

Analyst comparison for #143 at `2bae29b68`, 2026-12-12. Attribution deferred.
[Statement](../../TruthCore/Logic/ActualAssent.lean) ·
[Proof](../../TruthCore/Results/Logic/ActualAssent/Solution.lean) ·
[Records](../../specs/actual-assent.toml) ·
[Attempt](../../corpus/attempts/fc95a1f2-d908-4131-b704-a39df1098a93.json)

## The exact difference

Take the same finite probability space of complete interpretations
with measurable singletons. Write J for all the inputs of `9f41becb`
and K for all those of `3072e9df`. The latter asks that some actual
concrete root exist throughout the accessible worlds (`d516423a`).
J asks for an actual concrete root (`dc397705`). Both retain inputs
1 through 10 of the [mediated argument](investigator-assent.md#where-the-argument-enters),
including the GOD_1 to GOD_4 naming rule `1ec205ed`. C is the same
existential question `8626f8a5` throughout.

Result `62db2853` applies [the joint criterion](joint-assent.md)
`198fa23d` twice. The second application uses identity accessibility
in an auxiliary profile. The proof checks equality of all eleven events
with J's inputs. The rival and K refer to the original accessibility
relation. The criterion in turn uses the assent theorem `92412215`.

| Affirmation | Error probability |
| --- | --- |
| J | L = 1 − P(J) |
| K | L + P(J without K) |
| C | L − P(C outside J) |

For a single consideration under `f756d4b6`, `eaee221f` and `0c1a5185`,
with symmetric unit error and suspension costing 0 < k ≤ 1/2, each
full verdict holds exactly when its conjunction's error is below k.
The consideration favors belief in C exactly when C's error is below k.
Cases newly counted inside J were already successes for C. Avoiding
misleading answers and obtaining true ones matter for subsequent
reasoning, but neither aim fixes the price of suspension or the weights.

## Does the name require necessity?

Let D require every GOD_4 bearer to exist throughout the accessible
worlds. This is a de re constraint. It allows nobody to be named.
The proof of `9f41becb` names the root itself, so J with D gives K.
Adding D to both gives identical conjunctions. If the name applies
to at most one individual wherever K holds (`33b18ae7` there),
J with D equals K alone. The extra risk of K is at most 1 − P(D).
Probability one for D suffices for agreement of the full verdicts.
The last inference takes probability one, which exceeds the threshold for belief.

The [worked rows](../../TruthCore/Results/Logic/ActualAssent/Applications.lean)
use the [producer pair](../../TruthCore/Results/Explanation/RootAlternation/Coverage/Naming/Applications.lean)
of `producers`, `both` and `contrast`. In the return case the recipient's
existence explains the source's existence. Both can disappear. Without
the return the source persists. Keep all actual causes and grades fixed.

| Assignment | Return | Naming rule | J | K | D | C |
| --- | --- | --- | --- | --- | --- | --- |
| Name the source | No | yes | yes | yes | yes | yes |
| Name the source | Yes | yes | yes | no | no | yes |
| Restrict the name to bearers existing throughout | No | yes | yes | yes | yes | yes |
| Same restriction | Yes | no | no | no | yes | no |

The restriction empties the extension in the last row. It changes what
is named while retaining the two interpretations of production. It is
a way to honor D, not a consequence of D alone. With the illustrative
weight 19/20 on return and k = 1/10, the original J and C have zero
error while K has error 19/20. After restriction, all three have error
19/20. The example gives no evidence for these prices or weights.

I favor requiring necessity for identification with an ultimate
source if that source must account even for the possibility of a
populated world without it. A local account can instead ask who
supplies actual recipients and leave other populations to different
sources. The actual description has force for this local task.
It leaves the wider demand open. The return is especially costly
if giving a recipient its very existence already explains that
existence and explanation excludes cycles. The producer table gives
causal credit to the source without imposing that explanatory step.
Test whether the source's existence must explain this recipient's
existence, given that its contribution goes through intermediaries.
Independent support for that step and exclusion of explanatory cycles
would count against the return. A defensible separation of causal
production from explanation would weaken that objection. Both routes
still need warrant for causal reach and for naming, and a calibrated
case for the joint risk. Neither identification nor denial follows
from the table.
