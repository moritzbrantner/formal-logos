# Does a limit of suppliers still supply?

Analyst formulation for #143, attribution deferred.
[Conditions](../../TruthCore/Causality/SupplierRecords.lean) ·
[Proofs](../../TruthCore/Results/Causality/SupplierRecords/Solution.lean) ·
[Records](../../specs/supplier-records.toml) ·
[Attempt](../../corpus/attempts/e0909c77-f4fc-4fae-920e-ce3d048a97ad.json).

## What the choice of topology can buy

The [applications](../../TruthCore/Results/Causality/SupplierRecords/Applications.lean)
give two equivalences. Keep the candidate identities, concrete classifier
and actual grounds of [compact suppliers](compact-suppliers.md) fixed.
Assume an accessible world (`390ac3ab`) and that each pair of accessible
populations contains a common accessible population (`09e9333a`).
Require closed accessible concrete populations (`9cb198a1`) in the topology sought.

| Further premise | There exists such a topology making this set compact | Equivalent conclusion |
| --- | --- | --- |
| Each accessible population includes an actual concretum (`0c641ea9`) | The actual concrete population (`37553aef`) | A necessary actual concretum (`b19ffd92`) |
| When a dependent remains, some actual ground remains (`2c8359f1`) | The set of actual concrete grounds for each necessary actual concretum, all in one topology (`c137c07b`) | Each such individual with an actual concrete ground has a necessary one (`fd70e443`) |

Here necessity is existence of that individual at every accessible world
(NECESSARY_2). Its role elsewhere is open. The forward directions use
`witness`, `individual` and `supply` (`ef46e1a4`, `4f407f13`, `e874f6d2`).

Both reverse directions work in the **same** topology `byAbsence`, even
without those background premises. Generate opens from the complements of
accessible populations. No generating open contains a necessary concrete
individual. Every open neighbourhood of one therefore contains everyone
(`neighbourhood`). In a cover of a set containing that individual, a single
member suffices. Empty supplier sets are compact too. Contrast
`RootReplacement.unlimited` (see `a2d34789`), which uses the indiscrete
topology on worlds. This argument allows open sets of absent bearers.

Thus an unrestricted search for a suitable topology can give back exactly
the desired conclusions. Yet this particular topology obstructs an
argument from closed sets. A nonempty closed set contains every necessary
actual concretum, including the recipient itself. Whenever the recipient
has a supplier and does not supply itself, closed tests for contribution
as below cannot match its grounds (`obstruction`). Compactness and
closedness come apart here.

## A test using actual exercise

The [joint records](joint-causal-groups-733.md) distinguish admission,
exercise and occurrence. A row retains the record witnessing one
`ExerciseContribution.Step`. It counts bearers of occurring contributor
events when the effect occurs, belongs to the selected recipient and is
marked as its existence. Mere enablers are excluded. Unlike the paths of
`9dfa0bbc`, this keeps one direct step. The export to weak partial ground
in `802dca78` addresses a different relation on facts.

For each necessary actual concrete recipient, assume the following.

- `3a0df423` identifies its actual concrete grounds with the actual concrete
  bearers in some such row. The bridge requires both soundness and coverage.
- `16322f8f` makes each row closed relative to the actual population.
  Each nonmember there has a neighbourhood excluding all actual members.
- `563b7445` lets finitely many rows cover all these actual concrete
  contributors. Each row may contain infinitely many bearers.

Then the suppliers form a relatively closed set (`relative`). In the
[limit application](../../TruthCore/Results/Causality/SupplierRecords/Applications.lean),
if the candidates eventually supply the recipient and converge to an
actual concrete individual, that individual supplies the recipient too.
This holds for any nontrivial filter, before assuming compactness. It
leaves open whether a limit belongs to the actual population.

With a compact actual population, `compact` (`e73921cb`) gives `c137c07b`. Compare the
sufficient condition in `CompactSuppliers.ofClosedSupplies`, which uses absolute
closedness. In reverse, when rows are relatively **open**, agreement
`3a0df423` and compact supplier sets imply finite row coverage (`finite`).
This direction needs neither population compactness nor closed rows.

## Same recipient and populations

In `comparison` (`16bf8be6`), keep the populations of `e2ff6c87` with
recipient zero. In world n the natural indices from n onwards, zero and
the extra point exist. All count as concrete. At the base world zero
everyone exists. Every positive index directly grounds zero here and
disappears somewhere. The extra point and zero persist. The space is the
one-point compactification of the discrete naturals. The positive indices
converge to the extra point (`sequence`). Both tables stipulate one occurring token
per bearer, all marked as existence, a single scenario, no enablers
and an unused empty generic cause field.

Every positive index has its own exercised singleton record for zero.
One further admitted record includes the extra point and every index above
one. Its exercise and the grounding edge from the extra point vary together.

| Extra record | Coverage | Ground of zero present throughout |
| --- | --- | --- |
| Exercised | That record and the singleton for one suffice | The extra point |
| Idle | No finite selection covers the singleton contributors | None |

In both cases the rows are relatively open and closed, the actual population
is compact, accessible populations are closed and retention holds. Counting the
idle record as exercised while keeping the latter grounds breaks agreement.
The failed inference concerns suppliers of zero. The extra point remains
a necessary actual root in both tables (`sequence`).

## Provisional judgment on 2026-12-12

I give the record argument conditional weight for a system with independently
identified ways of contributing. For example, a device with finitely many
active input channels and a definite connection state for each input gives
a reason to test for finite coverage and locally stable membership. The
connection state can be checked separately from the output. A connected
standby input can be idle, so the state must also distinguish actual
participation. A grouping invented by collecting precisely the known
suppliers into one record gives no independent support.

The strongest alternative allows a fixed recipient and separate replaceable
contributions. Each participating input can be identified while there is
no finite list of shared operations covering them. Separate controls for
each input explain why a local test can settle one contribution while
leaving the others untouched. The idle case displays the logical cost of
this account even granting retention. Both cases stipulate the connection
between a contribution and the very existence of the individual. Device
operation can cease while the device survives, so the analogy establishes
neither side of that bridge. The existence of a suitable family of open
sets alone gives me no preference between the accounts.

I would revise this assessment for an account identifying actual existential
contributions independently of the grounding table, supporting a finite
cover and showing why one topology both preserves those exclusions and
gives compactness of the actual population with closed accessible populations.
The next discriminating test is whether the same actual contribution can be
distinguished from a standing capacity when the outcome and admitted
inputs coincide. The step from `fd70e443` to `d516423a` still takes
`b19ffd92`, descent `4eac680c` and excluded middle `ee4ab504` in
`ab94af43`. This establishes no identification of the root with God.
