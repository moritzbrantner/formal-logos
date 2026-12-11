# How far must descent among existence facts extend?

Analyst formulations for #143, attribution deferred.
[Statements and models](../../TruthCore/Explanation/LocalDescent.lean),
[proofs](../../TruthCore/Results/Explanation/LocalDescent/Solution.lean)
and [attempt](../../corpus/attempts/02159131-d5ab-44b9-96dd-bcabc35553b2.json).

## One starting point suffices

The [ancestry argument](existence-ancestry.md) can reach a necessary
actual root even when the explanation of the selected existence fact
includes an infinite regress. What matters for this proof is whether
the regress keeps returning to existence facts.

Fix the world w. An existence fact is earlier than a given one if a
nonempty path of admitted reasons leads from it to that fact. This
includes indirect paths through other kinds of fact. Concatenating
paths requires neither transitivity of explanation nor a temporal order.
A path back to the same fact counts. The new open premise
[`9429cd6e`](../../corpus/statements/9429cd6e-f55c-4acf-98a7-b6606d3584cb.json)
says that if any existence fact is contingent at w, one such fact has
both properties below.

- All existence facts earlier than it are true at w.
- It is accessible in Lean's sense (`Acc`) under this earlier relation.
  This covers **all** earlier existence facts recursively. Finding one
  short path, or tracing a finite portion of every path, does not suffice.

This premise is strictly weaker than `b0a92232`. The implication
`ofGlobal` (result `7dbdabbe`) pulls accessibility back along the
existence-fact map and takes truth from the first edge of each path.
The first model of `checks` (`cc4fc7f8`) separates the converse. The
condition on descent concerns a relation between individuals via their
designated facts. Modal accessibility still relates worlds.

| Result | Conclusion | Premises in addition to `9429cd6e` |
| --- | --- | --- |
| `necessaryConcrete` (`993c5fb1`) | One concrete individual exists at w and every world accessible from w (`b19ffd92`) | Agreement of facts and existence at all worlds `dfee0762`, ancestry `a96fb7a4`, some contingent existence fact `ef6ba28b` |
| `actualRoot` (`04f1fcc5`) | Such an individual that no concrete individual present at w grounds there (`d516423a`) | The same three plus the [support path premise](producer-root.md) `2aa97789` |

The proof uses classical logic and `RootDescent.acc_exists_minimal`.
Among the selected fact and earlier existence facts, retain those that
are contingent or concern concrete individuals. Every retained fact
is true here. If a minimal one were contingent, ancestry would supply an
earlier eligible fact. The concatenated path keeps it within the scope
of the local premise. Coherence then gives the same concrete individual
at w and at every accessible world. For the second result, any actual
concrete support would supply another earlier eligible fact by `2aa97789`.
The conclusion leaves open other explanations and support elsewhere.
Identification with God still requires the separate attribute and
naming premises.

The scope differs from `SelectedAccountAccessible`, which concerns
direct contingent reasons inside a chosen account. Here even a necessary
individual can have an earlier existence fact. `SelectedAncestry.Cone`
concerns actual concrete grounding, whereas this proof orders existence
facts and allows a contingent fact of a nonconcrete individual.
The local premise can be taken directly. Deriving it by `ofGlobal`, or
obtaining ancestry by the original producer argument, retains the
stronger background in that expanded route.

## Three tests at world `false`

Each model in `checks` satisfies coherence, ancestry, the contingent
starting premise and the support path premise.

- **Mixed.** All individuals are concrete. Only 0 and 1 exist at both
  worlds. Individual 0 grounds 1 here. Their existence facts form the
  beginning of the path 0 → 1 → 2. A second sequence of facts, none
  designated as anyone's existence, also leads to the existence of 2.
  Each such fact has the next as its reason. Thus descent among all
  reasons fails even at the selected fact. The existence facts from 3
  onward also regress, each explained by its successor. Accessibility
  among existence facts holds at 2 and fails at 3. Reasons are factive
  throughout. The path from 0 to 1 meets a live support requirement.
- **Regress.** The successor assignment of `ExistenceAncestry.checks`
  (result `b6632b24`) now covers every existence fact. All individuals
  are absent at the other world. Reasons are factive, and the earlier
  result also checks that the assigned reasons guarantee their targets
  across accessible worlds. At the other world the guarantee holds
  vacuously because the reasons are false there. No necessary concrete
  individual exists.
- **False earlier fact.** Use the two-world population `bareE` with the
  direct reason of the rooted example. Each individual exists at just
  its own world. The existence of individual `true` is admitted as a
  reason for that of individual `false` here, although the former is
  absent. Reasons are well-founded and there is no necessary concrete
  individual. This tests truth of earlier facts independently of descent.

The last two models have empty grounding, so the support premise holds
vacuously. Each fails a distinct clause of local descent. Neither proves
that every possible route to a necessary root needs that clause.
The omission search could not represent the arena's truth field. The
explicit Lean models supply the tests.

## Provisional judgment on 2026-12-12

The truth requirement has a direct rationale. Citing a particular
scribe's existence to explain a manuscript's production commits one to
that scribe having existed. A merely possible scribe would explain at
most how a manuscript could have been made. This rationale presumes
the admitted reasons report what actually contributed to the outcome.
An investigator's provisional hypotheses can fail that test.

Descent has a different burden. In a chain of copied manuscripts an
earlier exemplar can explain a reading in a later one. Where every copy
only transmits the same reading, tracing transmission leaves the origin
of that reading unanswered. This motivates looking for an independent
contribution. It gives little support for requiring **every** path
through earlier individuals to terminate. A copyist can originate a
reading while copying other material from a further exemplar. Even a
successful explanation of the reading leaves the ancestry of those
other contributions open. Extending an argument about transmission to
existence would also require showing what each earlier individual
receives and merely passes on.

I therefore favor the local premise over the global restriction for
this inference, while leaving its application open. The strongest
surviving regress here gives each member a true reason that guarantees
its existence across accessible worlds whenever the reason holds.
It can treat the demand for a further source as a distinct explanatory
task. The reason assignments alone establish no adequacy judgment on
either side. A discriminating next test would ask whether a particular
contribution can be supplied independently at a stage that also receives
other inputs. Evidence that every relevant contribution only passes on
what it receives, together with a reason why transmission requires a
source, would strengthen the case for termination. An account explaining
the selected instance by independent contributions despite an endless
ancestry would weaken it. Apply this test equally to personal and
impersonal sources.
