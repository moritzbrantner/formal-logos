# What varies when a necessary source contributes to a contingent effect?

Analyst formulations for #143 on 2026-12-12, attribution deferred.
[Definitions](../../TruthCore/Explanation/JointExistence.lean),
[proofs](../../TruthCore/Results/Explanation/JointExistence/Solution.lean) and
[attempt](../../corpus/attempts/acf344fc-e2c9-4604-8887-212268948084.json).

A source path can trace a contribution while another required input
remains unexplained from the proposed starting facts. If the records
guarantee their effects across accessible worlds, a full derivation of
a contingent existence fact faces a further test. Under the assumptions
below, each accessible world missing that existence fact must lack a
permitted input **outside the designated existence facts**. The input
can differ from world to world.

## Which path the argument needs

Keep the [contribution graph](contribution-descent.md). An arrow from
y to x requires a nonempty path of admitted reasons from y’s existence
fact to x’s. Either y is concrete or y’s existence fact is contingent.
The records in this test list facts. A contributor is an input credited
with the selected contribution, an enabler a condition also required
by the full record. These assignments alone carry no claim of causal
production. An arrow can span intermediate reasons of other sorts.

If any existence fact is contingent, select one such fact. Keep the
requirement that every earlier existence fact is true here, even if it
fails the eligibility test. Compare two demands on the selected fact.

- `6a7cefe9` requires a derivation from permitted inputs. At each step
  one admitted record suffices, with a derivation for **every** contributor
  and enabler. This is `FullSupply`. Branching can be infinite.
- `4723f093` only requires derivations of the contributors, recursively.
  This is `Supply`. The first demand implies this one by `full_supply`
  (result `b403a345`). The converse fails in the table below.

Add two open bridges. Each admitted record for existence must include
at least one eligible earlier existence fact as a contributor (`9ec0def4`).
Only individuals with no incoming graph arrow may have their existence
facts accepted as inputs (`15d6427f`). Other facts remain unrestricted.
A stop here means a permitted input to a derivation. It may have reasons.

Result `ef796578` projects the contributor derivation onto records for
individuals, keeping the eligible contributors. It uses
`source_path_of_contributor_edges` and `forced_iff_path` to obtain
`e3912d37`. One finite path suffices. Other contributors may be facts
about something besides existence. The rule does not assume that
different individuals have different designated facts.

The [existing route](contribution-descent.md#the-same-witness-through-the-argument)
then uses agreement of existence facts with existence throughout
(`dfee0762`), a contingent existence fact (`ef6ba28b`) and ancestry
(`a96fb7a4`) for necessary concrete existence (`b19ffd92`). The
support path premise (`2aa97789`) adds actual roothood (`d516423a`).
The new route gives an alternative to local descent. It leaves the
grounds for requiring the selected derivation and the bridges open.

The closest earlier derivation for individuals (`4bfd6980`) records
every actual concrete ground of a target. Here there may be different
records for the same fact, and the eligibility test selects contributors
within each. The implication from full to contributor supply is a
strength comparison with a bare premise. It adds no independent support.

## A test at each world of failure

Result `a74388e4` assumes that admitted records have true members and
effects here (`ActualResources`), that all their members together guarantee
their effect at each accessible world (`RulesPreserveTruth`), that existence
inputs are restricted to sources and that each contingent existence fact
has an eligible earlier existence fact. No contributor mapping is needed
for this test.

Take a true fact with a full derivation and fix any accessible world
where it fails. At each record used for a failing effect, some member
fails there too. Following the derivation reaches a failing input along
a finite membership path, possibly of length zero. It is true here.
If it were a designated existence fact, it would be contingent and
ancestry would give an incoming arrow at a source. This excludes a
derivation from existence inputs alone even if many sources cooperate.
It leaves open whether the missing input is an exercise, an enabling
condition or something else. A fact outside the range of the existence
map could still concern an individual.

The link test in `f85ac952` assumes that all stops are necessary. The
test here locates what varies without that assumption. In `a5046c7e`
a contingent fact, actual members of candidate complete grounds,
joint necessitation, linkage to a well-founded relation and excluded
middle yield a contingent fact with no candidate complete ground.
Here the induction is local to the derivation. An
input may itself have a record. The contained example in `af8321b9`
admits a base existence fact as a primitive resource. Requiring the
source restriction together with ancestry would rule out such a
contingent existence input.

## One table, two stopping policies

Result `4db75e7e` fixes the [mixed arena](local-descent.md) at world
false. Write E(n) for the existence of individual n and R(n) for a
fact of the other kind. All hold here. Only E(0) and E(1) hold at true.
The selected records are as follows.

| Effect | Contributors | Enablers |
| --- | --- | --- |
| E(1) | E(0) | none |
| E(2) | E(1) | R(0) |
| R(n) | R(n+1) | none |

Every listed member is a reason for its effect here. Every record
guarantees its effect across both worlds. The records cover the
displayed account of E(2), leaving other individuals outside its scope.

With E(0) alone as input, E(2) has a contributor derivation and the
source path condition holds. Every required fact in this account has
a record or is permitted as input (`Closed`). The regress through R
continues indefinitely. No contingent existence fact has full supply
under this policy. Permitting R(0) as well gives full supply at E(2)
with no change to the worlds, reasons or records.

## Provisional judgment

The positive case for the source restriction is strongest for something
entirely received from an earlier contributor. Crediting a recipient as
an independent input for that very contribution would leave out its
receipt. But the graph records bare reasons. A reason could explain
an enabling condition while the recipient supplies a different contribution.
A reason path alone gives no test for whether the whole contribution
was received.

If something contributes through its own exercise here, its existence
is a natural prerequisite. To count that existence as a contributor,
the argument still needs a reason why it helps explain the effect.
An account appealing only to a law can deny this. The burden on the
source argument is to show why the law needs a bearer whose existence
enters that account in the contributor role. Listing the bearer in a
record provides no independent evidence for that role.

The regress offers a reason for every R(n). Its rules also leave room
for the whole series to be absent while E(0) and E(1) hold. They
therefore leave the difference between the two worlds unexplained
from those shared facts. A defender who accepts the pattern as primitive
can consistently meet the local demand. Requiring derivation from the
shared inputs rules this out by imposing a stronger standard.

I favor the weaker demand for tracing a contribution. For explaining
why the recipient exists here and fails elsewhere, I give the path
little weight by itself. In this table R(0) already agrees with E(2)
everywhere, while E(1) survives the loss of E(2). The truth values
alone give no reason to credit E(1) with productive work. Admitting
R(0) explains the difference only to someone prepared to take its
variation as given. A personal choice and an impersonal condition face
the same question. I would revise this assessment given an independent
account of what the source contributes and why the varying input is
available here, or an account of adequate explanation without the
worldwise guarantee. Neither the projection nor the variation test
establishes a divine agent.
