# Can two independent suppliers confer the same esse?

Analyst argument for #143, 2026-12-12. Attribution deferred.
[Tests](../../TruthCore/Causality/JointSuppliers.lean) ·
[Proofs](../../TruthCore/Results/Causality/JointSuppliers/Solution.lean) ·
[Batch](../../specs/joint-suppliers.toml) ·
[Attempt](../../corpus/attempts/e67d1465-e3a7-49bc-9dfc-26645fd9576d.json).

**Even if either supplier suffices, the suppliers need not have a
common ancestor.** On the same plural graph one can also require
both contributions, each indispensable for one undivided result.
What would exclude both accounts?

## Varying the exercise

Fix [the actual graph at esse](maximum-causation.md) throughout.
An edge runs from a distinct actual bearer to one whose esse it
causes (`8163859b`). No efficient or temporal mode is specified.
For each recipient x, `trial` takes the exercises of all its actual
suppliers as contributors to one event, the delivery of x's esse.
It lists no further enabling conditions. In a row s the members of s
are active. A chooses admissible rows and D records delivery. Both
assignments can depend on x. Everyone is active in the actual row.
The [exercise test](joint-causal-groups-733.md) distinguishes the
coherence of this row from sufficiency across the admissible rows.

Here “active” names an input to a test. It is distinct from being in
act at esse in the fixed profile. A failed delivery leaves that profile
unchanged. The table therefore tests a proposed dependency of the
same token on exercises, without constructing another world in which
the recipient is absent. Treating every incoming edge as tracking
a contribution to that token is an **open**
interpretation. In particular, if some edges represent only
responsibility through an intermediary, their presence need not
mean there is a second separately variable exercise. All causal
credit comes from the fixed profile. The exercise rows alone show
no direction of causation. The [press example](actuality-esse-research.md)
concerns an imprint, an alteration of something already there. It
offers no instance of delivering the bearer's esse.

## What suffices for joining

Result `070afa0d` concludes `9cd1588d` on this graph. All four
premises concern the same assignments.

| Premise | Test for each recipient with a supplier |
| --- | --- |
| Isolation `ca4f05ff` | Each supplier can be active with only itself or its ancestors active. Any subset of that ancestry containing the supplier will do if admissible. |
| Individual sufficiency `c974abc5` | Every admissible row activating a given supplier delivers the result. Other inputs may be inseparable from it. |
| Retention `e37f561a` | Every successful admissible row activates some actual supplier. Which one may vary. |
| Intersection `474acf36` | Keep exactly the exercises common to two successful admissible rows. The resulting row is admissible and succeeds. |

Isolate each of two suppliers. Both rows succeed. Their intersection
therefore succeeds and retains a supplier. That supplier belongs to
both ancestries. A path of length zero is allowed. Together with
exclusion, composition and connectivity in `58f4f6e0`, this gives
`da09703b` on that profile. Existence of a maximum and the further
bridges to divine attributes remain separate questions.

Result `a285f6c3` checks the converse **under composition**. Given
joining, allow all rows closed under ancestry and let any active
supplier suffice. Each supplier's ancestry gives an isolating row.
Two successes share an ancestor of their active suppliers. If this
ancestor differs from x, composition gives it an edge to x. If it
is x, both rows include all x's suppliers by closure. Either way
the intersection succeeds. The model also checks coherence and
joint sufficiency at every recipient. Thus the mere existence of
suitable assignments has exactly the force of joining in this
setting. Choosing them from the desired joining adds no warrant.

## The plural rival

Result `7fc91934` uses the same [plural table](maximum-causation.md#what-the-rival-must-supply)
in all omissions. The maximum S and a second supplier B both cause
R's esse, and B alone causes P's. They satisfy `30f355a4`. No
supplier stands above both. This preserves exclusion, composition
and connectivity while S misses P. Every test with suppliers has
a coherent actual row and a jointly sufficient contributor list.

| Admissible rows | Delivery condition | Failed rule |
| --- | --- | --- |
| All | Every supplier active | Individual sufficiency |
| All | Some supplier active | Intersection |
| Only the all-active row | Every supplier active | Isolation |
| All | Always | Retention |

In the first row of the table, deleting either contribution while
retaining all others defeats delivery to R. Neither singleton
suffices. The two inputs have separate roles as conditions for the
same result. There is no division of esse into two parts. In the
second, activating S alone or B alone suffices and the intersection
activates neither. The third gives each exercise sufficiency by
restricting variation. The fourth permits delivery even with no
active bearer. These last two controls expose what the tests assume.
Neither degeneracy is evidence of how esse is actually conferred.
The omission search does not support the profile field `essenceOf`.
The four omissions are direct proofs on the specified tables.

For comparison, in the standing profile S also supplies B and P.
A row activating B in the upstream model must activate S. Either
exercise suffices for R there even though B cannot act in isolation
from S. Here the full bundle holds and the suppliers join.

The [retained-ground argument](retained-ground.md) asks whether
survival of a dependent at an accessible world implies survival
of some actual ground. Here success requires some actual supplier
to be active in the exercise test. A supplier's survival alone
leaves its exercise open. Even if both tests were aligned, the
quantifier allowing a different supplier each time does not require
two successes to share a supplier. The second row demonstrates
this gap for exercises. No modal inference transfers between tests
without a bridge.

## Provisional judgment

A particular origin could be essential to this very recipient.
If every successful exercise includes a fixed set of indispensable
contributions and those contributions suffice, intersecting successes
preserves delivery when the intersection is admissible. That rationale
works just as well for a conjunction of independent inputs. The
positive case for individual sufficiency is strongest when one
supplier confers the whole act through others and the others exercise
a power inseparable from that source. This gives a reason for
co-activation within such an order. Assuming the order already
would beg the question against the plural rival.

I would keep the joint requirement as the strongest surviving account
here. It allows each supplier to make a difference to delivery while
preserving one effect, retention and intersection. The price is a
basic law coordinating inputs from different sources or a further
account of their coordination. The single target places no restriction
on how many conditions the law can require. No evidence here settles
whether the law is adequate for esse. The strongest next test is
whether the exercise of one supplier in giving this very act requires
efficacy conferred by the other, and whether that conferral also
causes the supplier's own esse. Application to an exercise and
causation of its bearer's esse remain distinct. A reason for both
steps could support ancestry even without individual sufficiency.
