# What can a finite inspection tell us about the source of a contribution?

Analyst tests for #143, attribution deferred.
[Panel and tests](../../TruthCore/Explanation/BoundaryEvidence.lean) ·
[Proofs](../../TruthCore/Results/Explanation/BoundaryEvidence/Solution.lean) ·
[Attempt](../../corpus/attempts/b244f17b-f2bf-43d9-ad73-ad2eebb837f3.json)

A transfer inside a region can be large because one item goes round and
round. Count what leaves separately. An investigator who knows how much
could have come in, including what was already in stock, can sometimes
exclude the account that everyone inside only passed on what they received.
The question for [contribution descent](contribution-descent.md) is whether
that gives a reason to accept a source for an existence fact.

## What has to be known

Fix a finite panel of accounts, a common unit and one interval. A transfer
within the panel has one sender and one receiver. The output column counts
deliveries outside the panel. For example, take numbered tickets that a
recipient has to surrender to get in. Each ticket can be handed on many
times before use. If a recipient can get in and keep the ticket for someone
else, that use cannot be counted as a separate delivery. The surrender
rule gives an independent reason for the budget. It says nothing about
whether any issuer actually appears in the panel.

Result `9c702dab` gives a conditional route to `e3912d37`. Its four
premises concern the same panel and the same facts at w.

* Under `6f9195ba`, every positive internal transfer follows an arrow of
  `ContributionDescent.graph`. A path of one or more reasons links the two
  bearers' existence facts. The sender is concrete or its fact is contingent.
* Under `a737616c`, unless the bearer's existence fact is a permitted input,
  separate output plus transfers sent must fit within transfers received
  plus the allowance for outside receipts and stock.
* Under [the input restriction](joint-existence.md) `15d6427f`, a permitted
  existence input has no incoming arrow in the original graph. An incoming
  arrow from outside the inspected panel counts.
* Under `2d5ca1b3`, total separate output exceeds the total allowance.
  Each account with positive output has a contingent existence fact and
  every existence fact earlier than it is true at w. Lower bounds suffice
  for output and upper bounds for the allowance.

Take all accounts whose bearer fails to belong to every solution of
transmission from graph sources. No permitted input lies there. A positive
transfer from outside this set would bring membership in every solution.
Sum the budgets inside the set. Each internal transfer cancels, even on a
cycle. Every remaining outgoing transfer only lowers what is available
for separate output. Thus the excess requires some positive output at a
bearer included in every solution. This is the **same bearer** for all
solutions. It has a finite source path by `forced_iff_path` (`663d6bb6`).
No upper bound on the extent or throughput of the unobserved region enters.

From `e3912d37` result `b647e4b1` reaches the necessary actual root
`d516423a` with agreement `dfee0762`, ancestry `a96fb7a4`, some contingent
existence fact `ef6ba28b` and the support path premise `2aa97789`. That
argument keeps its own premises. The ticket interpretation supplies none
of the bridges to existence.

## What an investigator could distinguish

Result `34b44f73` uses the two arenas from `ContributionDescent.checks`.
In every case a feed sends one unit to the meter, which delivers one.
The investigator sees the roles, internal transfers and output. Bearer
identities behind the roles are hidden. The meter always belongs to 2.

| Interpretation at false | Feed | Outside receipts and stock allowed at feed | Permitted existence input | `e3912d37` |
| --- | --- | --- | --- | --- |
| Source alongside a regress | 0 | 0 | 0 | Yes |
| Regress with a boundary allowance | 3 | 1 | None | No |
| Regress with a permitted input at a recipient | 3 | 0 | 3 | No |

In the first arena the two reason links through 1 give an arrow from 0 to
2. In the other arena every n has n + 1 as a reason. The second case allows one unit
for outside receipts or stock. A regress can treat the full assignment
as primitive and pass on one unit from 4. The same allowance fits zero
outside receipts and one unit already in stock. In the third case the
policy permits an input at 3 even though 4 gives a reason for 3. This
fails the input restriction. Neither interpretation needs to
deny what happens at the meter.

`Knows` means truth at every admitted alternative. The epistemic alternatives
are whole accounts. Each has its own internal worlds for testing contingency.
In the first case, among these three alternatives, the investigator knows
`e3912d37` exactly when agreement is required both on the boundary allowance
and on whether the input restriction holds. Agreement on that policy
represents additional understanding of what counts as an input. An
instrument reading does not provide it. With arbitrary alternatives,
`c9b9b55b` gives knowledge and actual truth under reflexivity and knowledge
of all four panel premises. The choice of witness may differ across
epistemic alternatives. No claim is made about degrees of belief.

## Can precise readings settle the boundary?

[Worked application](../../TruthCore/Results/Explanation/BoundaryEvidence/Applications.lean)
`finiteReadings` combines the local observation result `bc102e16`, the
escaping source example `2ef20c9f`, the bounds in `76278d0b` and the
nonuniform transfer equation in `b361eb10`. Observe any finite set of
positions on the successor chain. Even exact readings can agree. Take
the bounded positive outputs `chainP`, with each output obtained from
the next by a factor `chainQ` strictly between zero and one. For every
sufficiently distant d, preserve that output through d, cut it to zero
above d and inject the output at d. The same equation holds away from d.

The binary indication obeying local transmission and on at zero agrees
at every inspected position with the presence of a finite derivation
from d. Without any input there is no such derivation at zero. The
boundary case of the existence comparison still fails `e3912d37`.
These are separate interpretations of the successor pattern. Measuring
a real amount or a binary state does not establish an accounting unit
for existence. This calculation also explains why I would not infer a
small total allowance merely from observing loss at every inspected step.

## Why an invented panel adds nothing

The converse test in `c9b9b55b` assumes agreement, a contingent existence
fact, ancestry and truth of all earlier existence facts. In that setting,
merely being able to choose a policy and a two-account panel satisfying
the four premises is equivalent to `e3912d37`. Given the conclusion,
`sourceOnPath` finds a source and target. Assign one unit between them
and permit the source fact itself. This constructs a record without
observing anything.

The closest ledger comparison, `FiniteThroughput` (`91e4b2c4`, `9a8c1cf9`),
bounds total throughput over the whole roster, finds a net exporter from
a one-way transfer and tests arbitrary assignments for an actual root.
Here a finite open region can have incoming transfers. The output test
allows cycles and only the inspected accounts have budgets. The converse
concerns transmission along eligible reasons and a contingent target.
A complete incoming list in `SupplierAudit` and a cut on an identified
entrance in `RelaySourceRecognition` ask for different information.
Neither an identity list nor control over those links is assumed here.

## Provisional judgment on 2026-12-12

I would accept the inference against pure relay for independently counted
items that cannot be used twice, given sound bounds. Even then a newly
issued ticket can come from an office that depends on a parent office
for its authority. The right to issue tickets and the tickets themselves
follow different rules. The same authorization can cover many issues.
The counting argument therefore gives little reason to move from
origination in one respect to an absence of earlier reasons for the
issuer's existence.

I find no independent unit of existence with a comparable surrender rule.
In particular, one fact may figure in explanations of several others
without ceasing to hold after the first use. That directly challenges
charging each explanation as a separate outgoing expenditure. A regress
with a positive boundary can account for each local delivery while
leaving the full pattern primitive. A source also owes an account of
its positive contribution. A preference for an explanation of the
pattern would favor the source only if its own contribution is better
explained under that same standard.

I would revise this assessment for an independently identifiable
contribution to existence whose use precludes a second use, with a way
to bound all other receipts and a reason why receiving existence
prevents an addition of that very contribution. Absent such evidence,
the formal test gives no new reason to prefer a source over these rivals
for existence. That leaves direct acceptance and the other arguments
for the premise open.
