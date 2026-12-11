# Necessary existence in the Scott and Gödel 1970 embeddings

Working comparison for [existence phase B, #274](https://github.com/moritzbrantner/truth-core/issues/274). Source witnesses are the pinned AFP [Scott `GoedelGod.thy`](../../corpus/passages/afp-goedelgod.json) and [Gödel 1970 `GoedelVariantHOML1.thy`](../../corpus/passages/afp-notes-goedel-homl1.json). They document *formalizations*, not unpinned original manuscript intentions. [Original PR #324](https://github.com/moritzbrantner/formal-logos/pull/324)

## Separately established results

| Result | Verdict | Exact scope |
| --- | --- | --- |
| [`SCOTT-GOD-LIKE-NECESSARILY-EXISTS`](../../corpus/results/SCOTT-GOD-LIKE-NECESSARILY-EXISTS.json) | Derived conditionally | Scott T3 from A1a, A1b, A2, A3, A4, **A5**, symmetry and excluded middle. A5 and the other premises are not proved true. |
| [`SCOTT-A5-INDEPENDENCE`](../../corpus/results/SCOTT-A5-INDEPENDENCE.json) | Countermodel | A1a–A4 do not entail A5 (or T3); a finite S5 model satisfies them without A5. This does not show A5 is false. |
| [`SCOTT-NE-WORLD-ISOLATION`](../../corpus/results/SCOTT-NE-WORLD-ISOLATION.json) | Derived without positivity axioms | With *all* intensional properties admissible, `NE x w` holds iff every world accessible from `w` equals `w`. The world-indexed singleton property is admissible under full comprehension. |
| [`SCOTT-NE-FULL-FILTER-AGREEMENT`](../../corpus/results/SCOTT-NE-FULL-FILTER-AGREEMENT.json) | Derived without axioms | A stipulated property filter on **both** essence and necessary-existence quantifiers reproduces Scott's definitions when all properties are admitted. |
| [`SCOTT-NE-INVARIANT-FILTER-TRIVIAL`](../../corpus/results/SCOTT-NE-INVARIANT-FILTER-TRIVIAL.json) | Derived without axioms | With only world-invariant properties admissible in both quantifiers, every bearer satisfies filtered NE under the same possibilist, constant-domain embedding. This does not prove actualist existence. |
| [`SCOTT-NE-INVARIANT-FILTER-COUNTERMODEL`](../../corpus/results/SCOTT-NE-INVARIANT-FILTER-COUNTERMODEL.json) | Countermodel | In one explicit two-world universally accessible frame, invariant-filtered NE holds but unrestricted Scott NE fails. |
| [`SCOTT-NE-BOOLEAN-FRAGMENT-CLOSED`](../../corpus/results/SCOTT-NE-BOOLEAN-FRAGMENT-CLOSED.json) | Derived without axioms | Admissible properties defined as Boolean readouts of one supplied atom contain that atom, truth and falsity, and are closed under negation and conjunction. This is a finite language, not a metaphysical account. |
| [`SCOTT-NE-BOOLEAN-STABLE-BEARER`](../../corpus/results/SCOTT-NE-BOOLEAN-STABLE-BEARER.json) | Derived without axioms | If the supplied atom does not change value for a bearer, the bearer automatically satisfies filtered NE in every frame, regardless of changes for other individuals. The triviality survives *locally*. |
| [`SCOTT-NE-BOOLEAN-FRAGMENT-COUNTERMODEL`](../../corpus/results/SCOTT-NE-BOOLEAN-FRAGMENT-COUNTERMODEL.json) | Countermodel | A two-world, two-individual universal frame has an admitted world-varying property but excludes its selected-world and selected-individual naming properties; filtered NE holds for one bearer and fails for another, while unrestricted Scott NE fails for the first. |
| [`SCOTT-MODAL-COLLAPSE`](../../corpus/results/SCOTT-MODAL-COLLAPSE.json) | Derived conditionally | From the same Scott axiom set used for T3, every proposition implies its necessity in the embedding. This is not a theory-free property of God. |
| [`GOEDEL-1970-INCONSISTENT`](../../corpus/results/GOEDEL-1970-INCONSISTENT.json) | Inconsistent conditional axiom bundle | The specified 1970 Ax2a, Ax3 and Ax4 cannot hold at any world in that **different** embedding. Scott's essence and NE are not the 1970 definitions. |
| [`ACTUALIST-POSSIBILITY-BOUNDARY`](../../corpus/results/actualist-possibility-boundary.json) | Antecedent excluded conditionally | In the different 1970 actualist embedding, Ax3 plus symmetry already imply that no accessible world contains an existing God-like witness. The empty property is an essence, so NE would require an existing bearer of False along the reverse edge. The old conditional existence theorem is valid but vacuous under its own retained premises; partial-bundle satisfiability does not establish possible God-likeness. No conclusion about ordinary theism or Scott follows. |
| Positivity of Scott's NE, `P(NE)` | Open substantive commitment | A5 is independent of the preceding axioms. Neither the independence model nor a world-isolation characterization proves that the axiom is false or rationally unjustifiable. |
| Metaphysical admissibility of properties | Open | Neither unrestricted HOL comprehension nor world-invariance has been justified as the correct domain of genuine essences. Other defensible restrictions and actualist existence predicates remain to be tested. |

## What the new comparison establishes

The variant `FilteredEssence` restricts its comparison properties `Ψ`; `FilteredNecessaryExistence` restricts its candidate essences `Φ` using the **same** fixed admissibility predicate. This is a stipulated control, not an AFP source reading. The unrestricted agreement theorem guards against accidentally changing more than the property domain.

The two boundary cases matter: admitting every intensional property makes NE sensitive to the identity of accessible worlds, while admitting only world-invariant properties makes the filtered test automatically pass. **Neither extreme supplies a metaphysical account of why something exists or why necessary existence is positive.** The finite model only separates formal definitions; it does not rank complete worldviews or discharge a root premise.

## A finite generated-language control

The `BooleanGeneratedProperty atom` experiment takes an explicit Boolean primitive `atom : Individual → World → Bool` and admits only properties whose truth is computed from that one bit using a unary Boolean truth function. This admits just four possible readouts (truth, falsity, the atom, its negation), whether or not some coincide extensionally. Closure under all ordinary propositional Boolean operations follows from the proved conjunction/negation closure. In contrast, it does not automatically admit all world-invariant properties, so **this is not a set-inclusion intermediate between the two preceding filters**.

The finite countermodel uses the following atom table with universal accessibility:

| Individual | World `false` | World `true` |
| --- | --- | --- |
| `false` | true | true |
| `true` | true | false |

- The atom is an admitted world-varying property. Neither the property that names only world `false` nor the property that names only individual `false` is expressible as a Boolean readout of it.
- The first individual has an invariant atom value, so filtered NE is true of that bearer at world `false`. Full Scott NE is false there, since another world is accessible.
- The second individual has the atom's negation as an essence at world `true`, but nobody exemplifies that property at world `false`; filtered NE is therefore false there.

This makes the filter **nontrivial**, but exposes two unfinished commitments. The primitive is supplied by the model, not independently justified by a theory of essences; an arbitrary primitive could itself encode names. Moreover, an invariant primitive profile still makes filtered NE vacuous for that bearer. The experiment is conducted in the same constant-domain, possibilist embedding without an actual-existence predicate. It proves neither actualism nor the metaphysical possibility of the depicted worlds.

## Next obligations

1. Investigate which primitive properties, identity/haecceity operations, and modal or quantifier constructors a *defensible* property language must contain. The Boolean-generated control tests exclusion of two named properties and a finite essence failure; it does not yet justify its primitive, treat arbitrarily complex properties, or model actualist existence. Test language enlargement without choosing syntax because it produces a preferred theorem.
2. Compare source-grounded Anderson and Fitting alternatives under their *own* quantifier and positivity semantics, keeping Scott and Gödel 1970 separate.
3. Independently defend or challenge `P(NE)` and clarify how formal `NE` could connect to metaphysical necessity, actuality and grounding. These are still epistemic-frontier questions, not completed Lean theorems.


## Actualist antecedent audit (2026-10-31)

A proposed typed adapter from the existing 1970 actualist conditional to the
shared Kant necessary-being predicate was rejected on nonvacuity grounds. With
`ex x v := m.ExistsAt v x` and the same frame, identity-property reasoning could
preserve a hypothetical God-like witness; it cannot supply the antecedent.
The new boundary needs only Ax3 (1970 necessary existence is positive) and
symmetry, not Ax2a, A4, Ax4, reflexivity or excluded middle. Its import of the
existing empty-essence proof and complete argument are in the linked result.

The earlier satisfiability witness has a world but no accessibility edges. That
makes its possibility antecedent false; it never supplied the needed possible
God-like individual. The larger Ax2a/Ax3/Ax4 inconsistency result remains a
separate stronger-bundle result. Neither this correction nor Scott's distinct
consistency control establishes real-world truth of positivity axioms or a
metaphysically warranted admissible-property domain.

## Where the modal source steps belong (2026-11-26)

Scott's T1, C and T2 are steps within the stated embedded derivation. C2 obtains
ordinary existential exemplification with reflexivity, separate from a rigid
witness across worlds. The 1970 Th1 and Th2 retain their actualist necessary
inclusion and existence condition. Application to the case requires a viable
possibility premise and a bridge from the selected God-like property to the case
profile.

[Scott embedding reading attempt](../../corpus/attempts/bf516bc2-571b-4fb0-a39a-168b133e525b.json), [Gödel 1970 variant reading attempt](../../corpus/attempts/4e3c2dcb-b0da-4f04-8539-a93cfe372a0e.json).
