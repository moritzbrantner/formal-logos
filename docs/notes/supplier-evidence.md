# What would coordinated contributions tell an investigator about a common source?

Analyst argument for #143, 2026-12-12. Attribution deferred.
[Definitions](../../TruthCore/Causality/SupplierEvidence.lean) ·
[Proofs](../../TruthCore/Results/Causality/SupplierEvidence/Solution.lean) ·
[Batch](../../specs/supplier-evidence.toml) ·
[Attempt](../../corpus/attempts/aeb93ba8-11d8-4cb7-b6a4-2c77cac149bd.json).

**Ask whether a mismatch would be visible.** Imagine two inputs to
a joint operation, each capable of two modes. We have an exact record
of possible pairs, showing both matches and no mismatches. Under the
same restrictions on what can influence each input, the record can
settle a choice between two graphs or leave both available.

| Which pairs would be reported? | Standing graph | Plural graph |
| --- | --- | --- |
| All pairs | Fits | Cannot fit |
| Only matches | Fits | Fits |

Result `66222f1b` computes these alternatives. The second row can
describe a test that records successful deliveries alone, where the joint
operation succeeds exactly on matching modes. Both modes are then seen
on each side even when the two suppliers can vary separately. These
are stipulated tests. We have no such register of causes at esse.

## The exact reason for preference

The [standing and plural tables](maximum-causation.md) agree that S
and B each supply R at esse. Only in the standing table does S supply
B. In the plural table S and B have no upstream suppliers. The tables
differ elsewhere too. The observation here is confined to this pair
at R. We compare all input types and all local output functions for
each table. The `identifiedSet` of the graph label retains a table
exactly when at least one such model gives the reported set.

Fix the filter before comparing. For **any** nonempty set of reported
pairs within it, `31f09440` gives the following rule. Take a first output
from any report entry and a second output from any entry. If the filter
would retain that pair and it is missing, prefer the standing table
on grounds of fit. Every plural model in this class fails. Otherwise
both tables fit. We learn nothing here about relative probabilities
among fits.

For the standing table, let a setting at S range over the reported
pairs. S reads the first coordinate, B the second. For the plural
table, let each supplier read its own setting instead. This generates
all combinations of the reported values. Selection leaves the desired
set exactly in the second case. These constructions show fit even
with the same input type for both. Choosing settings from the report
gives no reason to believe those settings actually exist.

If either side reports only one value, every recombination is already
present. Both tables fit even with full reporting. Necessary existence
does not entail a fixed manner of acting. But if the proposed sources
have invariant contributions as well, a test of their variation has
no leverage. Nor does an invariant output by itself imply necessity.
The profiles fix actuality throughout and carry no modal conclusion.

## From a gap to a shared ancestor

Result `8b048965` concludes the existing `9cd1588d` on
`MaximumCausation.graph p`. A bearer in act at esse supplies another
when the two are distinct and the first causes the second's esse
(`8163859b`). Keep these edges fixed throughout. An output is a
feature of the contribution to a given recipient, recorded for each
assignment of settings to actual bearers. Hold the meaning of each
setting and output fixed. Three premises enter.

- **Locality** (`28e23375`). The output depends only on the settings
  at the supplier and its upstream bearers, allowing paths of length
  zero. This is the bridge from variation in exercise to ancestry at
  esse.
- **Coverage** (`62459bbe`). For each ordered pair of distinct suppliers
  to one recipient, the retained range over *all* assignments equals
  the report. This assumes the effect of independent variation on the
  range, even if some assignments are unavailable individually.
- **Gaps** (`1c40d1c2`). For every such pair, two entries in its report
  give a missing recombination that would pass the filter.

If the upstream sets are disjoint, take the first assignment on the
first set and the second assignment everywhere else. Locality fixes the
two outputs. Coverage puts the missing pair in the report, a
contradiction. Thus the paths meet. Equal suppliers meet immediately.
The argument works one pair at a time. Evidence for one pair gives no
license to generalize to every pair.

Add exclusion `18561596`, composition `b4987085` and connectivity
`eb88842a` for the same profile. Result `58f4f6e0` then supplies
`da09703b`, the causal scope of a maximum in being, used as `hGenus`
in [the existence argument](direct-root-supply.md) `3072e9df` when the
grade and cause fields agree. The [worked application](../../TruthCore/Results/Causality/SupplierEvidence/Applications.lean)
`viaReports` makes the composition explicit using `profileOf`.
Neither the existence of a maximum nor
any of the other inputs to that argument follows from this comparison.

## Provisional judgment

I would accept the preference in the first row **given independent
grounds for the protocol and locality**. It protects a concrete
prediction. With two separate sources the cross pair must be attainable
and would be registered. A shared source can govern both outputs
through one varying input. The second row defeats the prediction about
registration. A joint requirement gives a positive reason for that
selection effect. For instance, an operation that needs two settings
to agree can fail on a mismatch while both contributors remain active.
The [indispensability test](joint-suppliers.md) `7fc91934` addresses
removal of a contributor. The new filter concerns the modes supplied
when both contribute. It does not derive indispensability.

In a controlled mechanism a separate audit of inputs can warrant
coverage. If each local output is fixed by its own setting and the
outputs of its direct suppliers, tracing those dependencies through
a well-founded network gives locality on **that** network. The worked
application `localOfParents` checks this when the parents are exactly
the incoming suppliers at esse and there is a reading for each node.
Neither the agreement of the outputs nor their shared end establishes
that these are the dependencies of esse. A shared timing signal can
coordinate two operations while supplying neither operator's being.
The worked application `sharedSignal` makes all suppliers
read S’s setting on both graphs. The full report then shows exactly
the two matches. All three premises hold in the standing profile.
On the plural graph only locality fails.
The [loan test](given-power.md) likewise distinguishes a condition of
acting from a cause of the holder's esse. Alternatively, a joint law
can restrict admissible input pairs directly. Then a mixed assignment
may change the range required by coverage. A finite record alone
cannot certify that a missing pair is unattainable.

I therefore see no basis here to require joining of all actual
suppliers over the plural rival `30f355a4`. Its strongest response
retains a single effect while requiring two contributions and explains
why completed effects alone show agreement. It owes an account of
that requirement if it claims to explain the law itself. Correspondingly,
the joined graph leaves the actual manner of shared control open.
Reopen with an independently delimited range including failed attempts,
a missing combination the protocol would record, and a reason why the
inputs fixing these contributions must follow paths of supply of the
bearers' own esse. A restriction applicable only to successful cases
or to the production of a change would miss that target.

## Nearby formal work

The proof takes the actual graph and the standing and plural checks
from `MaximumCausation` (`eee96668`), and the actual nodes from
`JointSuppliers`. The latter's `070afa0d` tests individual sufficiency
and intersection of successful exercise rows. Neither enters here.
`JointCooperation.MutualFit` tests co-occurrence of events. It has no
filter for paired values. `StructuralCausalModel.Identification`
compares probability laws and interventions. Here `Science.Identifiability.identifiedSet`
is applied to sets of values, with unrestricted functions local to the
specified ancestor sets. Those functions encode neither a probability
law nor an intervention on the existence of a bearer.
