# Can the same recipient keep a root while losing all its direct grounds?

Analyst argument for #143, 2026-12-12. Attribution deferred.
[Conditions](../../TruthCore/Causality/SharedOrigins.lean) ·
[Proofs](../../TruthCore/Results/Causality/SharedOrigins/Solution.lean) ·
[Applications](../../TruthCore/Results/Causality/SharedOrigins/Applications.lean) ·
[Records](../../specs/shared-origins.toml) ·
[Attempt](../../corpus/attempts/0efa24bb-2c39-4a72-a745-9a4a1f616740.json).

**Yes, conditionally.** Suppose a recipient has suppliers A and B. In
one alternative A changes to C. In another step B changes to D. Neither
original supplier remains. If the surviving suppliers themselves have
a shared source at each step, the same source can remain throughout.
The question is how much sharing at lower levels would suffice to
identify that source.

## The inference

Keep the concrete individuals and their numerical identity fixed across
worlds while allowing their existence to vary. An origin here means a
direct concrete ground of this individual's existence at that world,
in the sense of `ActualConcreteGround` (`a1b2e330`). Both endpoints
must be present and concrete. The selected ground may be a contributor.
Its individual sufficiency, any temporal priority, material ancestry,
efficient causation and the separate `Causes` field play no role.
A root has no such incoming ground (`52352824`).

Assume reflexivity at the base (`2b20b5af`) and exactly one root at each
accessible world (`26d6b671`). The further premise `140d8257` says any
two accessible worlds can be joined by a finite sequence of accessible
worlds. A step has an orientation u to v and can be traversed either way.

1. Some shared concrete recipient has a concrete ground in each world.
   From this recipient, descent along concrete grounds at u is
   well-founded (`Start`). Other individuals need not admit descent.
2. For **each** shared concrete individual grounded at either world,
   some concrete ground it has at u exists at v (`Keep` with the
   existence test). A ground at v therefore demands a ground at u.
   The supplier surviving from u can cease supplying.

These conditions define the steps. There is no prior metric of nearness,
assumed access from u to v or demand that either population include
the other. `SourceForest.WeaklyConnected` allows zero steps. With just
one accessible world the argument needs no shared recipient.

In `descend`, apply `RootDescent.acc_exists_minimal` at u to the
individuals present also at v with a path of surviving suppliers to
the starting recipient. A ground on either side would give another
such predecessor. The stopping individual is thus a root on both sides.
Uniqueness identifies it with each local root, so root status passes
along the path in either direction (`throughout`). Reflexivity includes
the base. The comparison `5106ed8f` gives stability and possible
coexistence, and `9cef874e` gives the necessary actual root `d516423a`
(result `8b3de198`, classical Lean). This proof also keeps the same
root throughout the accessible range. The target alone leaves its
grounding elsewhere open.

## What the step costs

The demand for an actual **recipient** in `Start` prevents just
selecting an already shared root as one's evidence. The descent
itself only needs a shared individual admitting descent. The distinction
matters for the [composite whole](worldwise-composite-ground.md) below.

The stronger premise `09f39a68` keeps a supplier active for that
recipient at both worlds. It implies `140d8257` (`61a5f0fd`, no axioms).
Under well-founded grounding at u, `sharedChains` identifies this
stronger pair test with a path from a shared root to **each** shared
concrete individual, all arrows active at both worlds. The path can
have length zero for a root. Under direct coverage of every other
concrete individual by a root at each world, given `Start`, **both**
pair tests are equivalent to having a shared root (`direct`). A defense
that invokes the common root to guarantee such sharing would reason
in a circle. Compare the direct coverage qualification for
[retention](retained-ground.md) in `c464fee9`.

## Tests on the same grounding vocabulary

In the controls below access is universal, all candidates count as
concrete, and the separate cause field is empty except for the whole models.
These interpretations test implications. They supply no evidence that
the described alternatives obtain.

* **Two changes** (`grid`, result `28c4ca89`). Each world has one
  root, the recipient and two intermediate suppliers, one from each
  pair of variants. Changing one choice preserves a supplier of the
  recipient and the root supplying every retained intermediary. Changing
  both removes all original grounds of the recipient. Distinct populations
  are incomparable. Thus even the active route can apply where
  [inclusion paths](population-paths.md) (`10e44618`) and retention
  from the base (`2c8359f1`) both fail.
* **A change of activity** (`switch`, same result). Both intermediaries
  always exist and have one common source. Only one supplies the
  recipient at each world, and they exchange that role. The weaker
  path exists. No active step crosses between worlds.
* **A change further up** (`tower`, same result). Add a recipient below
  the persistent individual of `PopulationPaths.Control.exchange`.
  Even the recipient's immediate supplier remains active. That supplier
  gets its own existence from different roots which never coexist.
  There is a shared start and a unique root in each world. No actual
  root exists throughout.
* **A new ground** (`secondSide`). Add a recipient below the root of
  `RootCoexistence.Model.demotion` at the smaller world. It keeps its
  supplier at the larger world. All earlier suppliers survive, but the
  old root itself gains a supplier. Taking the larger world as base,
  its root is absent in the smaller. Testing just dependencies at the
  smaller world misses the change.
* **No descent** (`endless`). Give the chain of `limitGrounder` a
  different root in each of two worlds. Each root directly supplies its
  entire chain. Each index n has the same additional ground n+1 in both
  worlds. The active pair test holds and every index is shared. No
  shared recipient admits descent from the first side, and no root is
  shared.
* **No shared dependent** (`wholeCase`). On the very profile of #1097
  (`e167d4d4`), each world has exactly one root, the same necessary
  whole. All proper parts change. The active pair test holds vacuously
  between distinct worlds and even the weaker path is absent. The
  whole directly supports its two disjoint parts in each world, with
  local fusion and strong supplementation. Its own necessity and
  support are assigned. This shows how little the necessary-root
  conclusion alone says about simplicity.
* **Mixed cohorts** (`mixedWhole`). Now permit the two slots to vary
  independently. There are four worlds. At each one `localBody`
  bijectively relabels the candidates for the local existence, support
  and proper-part tests of the original false world. Compare rigid
  individuals before applying that permutation. The whole directly
  supports both local atoms, each a proper part. Replacing just one
  preserves a shared dependent. Thus the active path argument itself
  applies to a composite even though no proper part survives from one
  corner to the opposite one. In `mixedPower` only the whole has
  causal power. Every contingent concretum has a ground (P2) and
  grounding is well-founded (P3). No proper part is necessary. The
  separate cause field again coincides with support. The local
  proper-part test uses the original order at the relabeled objects.
  The full `ReplacementCertificate`, including the explicit fusion
  and supplementation proofs on both original domains, concerns
  `wholeCase`.

The omission search could not handle the subtype of worlds accessible
from the base. The controls above are direct Lean tests.

## Provisional assessment

The strongest reason for a step is an account on which a contribution
to a particular individual's existence helps individuate it. If two
suppliers contribute and one such individuating contribution survives
a variation, that makes sense of the active test without demanding
one fixed supplier across all variations. The grid illustrates how
admissible separate changes would give paths. A single recipient can
also persist by having whatever fills a required role. In that account
the invariant is the recipient's requirement and the contribution it
receives. Tracking identity by those features allows replacement of
the contributor. The same account can apply to the intermediary,
which is exactly where the tower defeats the inference from a fixed
proximate origin. Requiring some supply, even the very same proximate
supply, leaves that issue undecided.

This develops [attempt 10c88ffa](../../corpus/attempts/10c88ffa-9f84-4a95-b62a-98c81c2e1b84.json)
without assuming a given ultimate producer essential to each creature.
Ordinary substitutions in a service preserve a user whose existence
is already presupposed. They support distinguishing role from occupant
but give no direct test of the identity of a bearer whose existence
itself is supplied. Likewise a material origin can identify a lineage
without identifying a present existential contributor. An independent
criterion of identity at **both** levels and a reason to admit
intermediate alternatives would change my assessment. Grounding
well-foundedness at the starting recipient remains open. Direct access
to a root through other arrows does not ensure it, as `endless` shows.

I give the result weight as a conditional route beyond inclusion and
global retention. I suspend judgment on the unrestricted path premise.
The whole-first account has a specific reason to resist it even with
one necessary root. If all dependents are proper parts and cohorts are
entirely replaced, a step between those worlds has no starting
recipient. The mixed model shows that admitting intermediate
worlds can restore paths without excluding the composite. Their
admissibility would require its own support. Finally `d516423a`
supplies one input on the route to `da3facd6`. Establishing that this very root excludes composition,
knows or wills anything, or merits the name God requires further
bridges.
