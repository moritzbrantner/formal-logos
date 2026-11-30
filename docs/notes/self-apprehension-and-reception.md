# Self-apprehension, reception and intellectual purity

## Question and first assessment (2026-11-29)

This independent continuation of [#2258](https://github.com/moritzbrantner/formal-logos/pull/2258)
examines one remaining warrant question: does genuine, immediate understanding
of oneself supply a reason to regard intellectual apprehension as a pure
perfection? The target is `44e39691-9c30-4d4e-8a7d-254f18a3ec97`
(`RootPerfectionIntellect.WisdomIsPure`), on the existing route toward
`29818edd-9f5a-5414-baa2-9a7d0c8abf18`. The
[owning attempt](../../corpus/attempts/d3f39864-24be-4d3d-bad5-7737c57c1f10.json)
records the scoped assessment, review and publication disposition.
The [2026-11-30 continuation](#a-present-self-ascription-and-its-actualizer-2026-11-30)
tests a particular self-ascription and then follows its actualizing condition;
the first assessment below is retained as its starting point.

**Finding:** epistemic immediacy and metaphysical unreceivedness answer
different questions. A positive account of immediate self-knowledge can retain
causal conditions for the understanding it presupposes. Conversely, an account
of learning by a potential intellect does not establish that every possible
intellectual act involves receptive dependence. Neither shortcut settles
purity or the source's possession of intellectual perfection.

The positive rationale for purity survives: actual grasp is distinguishable
from acquiring it, correcting an error or conducting a search. `44e39691` may
be held directly on that prima facie rationale; an argument would add support
without being a precondition of holding it. What would *establish* purity,
beyond that direct option, is a showing that the positive content of grasp has
a real realization without the receptive conditions excluded by `Pure` (see
[which reception `Pure` excludes](#which-reception-pure-excludes)). Whether the
adequate source possesses that perfection is a further question carried by the
route's other premises. This note supplies a warrant assessment and exact
formal reuse, not a proof of either claim; the updated provisional verdict is
[below](#updated-provisional-verdict-on-44e39691-2026-11-30).

The strongest [A4 account](causal-perfection-transfer.md#a-the-rivals-positive-account-on-matched-carriers)
retains [non-composing intrinsic modes](causal-perfection-transfer.md#same-demand-different-proposed-payments).
No argument here excludes them by simplicity. The
[will-versus-chance stop](will-versus-chance.md#5-what-discriminates-will-from-chance)
is unchanged.

Related investigations are cross-linked, not reconciled.
[#2301](https://github.com/moritzbrantner/formal-logos/pull/2301)
(`apprehension-and-emergence.md`) also finds the personal-versus-A4 comparison
underdetermined; its section "Pure perfection and eminent possession" states
the shared positive purity rationale and the symmetric burdens, which this note
cites rather than repeats.
[#2303](https://github.com/moritzbrantner/formal-logos/pull/2303)
(`interactivist-apprehension.md`) assesses interactivist constitution. Its
"novel reflective transfer" is transfer of learning to new cases; this note's
"transfer" is inter-act content transfer into a reflective act. The two senses
are different.

## Exact Lean reuse and its limits

In [WholePowerPerfection](../../TruthCore/Causality/WholePowerPerfection.lean),
`WisdomSelfUnderstanding.IntrinsicSelfKnowledge` is exactly
`∃ c, About c g ∧ Correct c g ∧ Apprehends g c ∧ CognitivelyGrounded g c`.
The same bearer occurs throughout. This formula contains no event, information
donor, acquisition history or independence condition. Its `About` relation
does not identify a cognitive act with its bearer, or deny that the act has
productive or constitutive conditions. It is also stronger than mere
understanding: correctness and cognitive grounding are additional conjuncts.

[SuppliedInference.constitution](../../TruthCore/Results/Causality/SuppliedInference/Solution.lean)
already supplies the relevant structural control (result
`03ef1cfa-bd4e-4e97-a2bc-279007115e87`, argument
`5d35f613-0b45-48ab-90d3-dda5e0c52fce`). In its mediated row, `comparison`
and `conclusion` are distinct events with the same recipient bearer, and the
certificate gives a nonempty actual contributor path from the former to the
latter. The bearer assignments are definitions of that fixed model. Source
coverage includes the recipient's constitution. This is an event interpretation
of one selected successful inference, not a realization of understanding or
an implementation bridge from the input protocol. No self-content is assigned
to these events. The result therefore checks the owner/event distinction;
it does not prove that real self-knowledge receives an input.

`ExerciseContribution.Step` requires occurring endpoints and an admitted,
exercised contributor record. It is neither epistemic support nor reception
of an intelligible form by definition. `FormReception.CanHaveForm`, in
[q.14 a.1](../../TruthCore/Latin/Aquinas/SummaTheologiae/PrimaPars/Question14/Article1.lean),
is instead aptitude for a form under a mode; it asserts no actual acquisition
event. `ForeignForm` permits a possible object's form without an actual
external individual. Consequently, a thought about an unrealized possibility
does not refute that interface. Nor does the existing false-content versus
correct-self-affection distinction in
[Intentionality943](../../TruthCore/Alternatives/Intentionality943.lean)
settle the reception of genuine understanding.

The exact source-preservation application is already proved by
[`SourceIntellectControls.subjectGroundedApprehensionPreserved`](../../TruthCore/Causality/SourceIntellectControls.lean).
It needs `GivingPreservesDeterminations` (`191395d0`), actual participated
esse, efficient total giving, `Pure k`, actual recipient uptake, and a
same-bearer realization condition:
`Has b k ↔ ∃ c, Correct c b ∧ Apprehends b c ∧ Grounded b c`.
It preserves positive intellectual content, not an identical thought token,
intentional object or finite mode. Repeating this application would supply no
new warrant for purity, totality, preservation or the realization condition.

## What the reception sources support

These are bounded readings of consulted primary texts, used to assess the
analyst proposals. No new author-attributed universal, source claim or witness
record is registered. The locators identify the inspected ranges; they do not
certify the whole works or establish their metaphysics.

**Aristotle.** *De Anima* III.4, 429a13–430a9, distinguishes initial learning
from later exercise and discusses thinking oneself. III.5, 430a10–25,
distinguishes a productive intellect described as essentially actual.
The possible-intellect account therefore cannot, without a further scope
argument, be cited as a universal requirement of passive acquisition by every
intellect. This does not settle the identity or interpretation of productive
intellect. III.7–8 also retain the role of images and sense in human thought;
later exercise alone does not establish independence from its enabling
history. [J. A. Smith translation, Book III](https://classics.mit.edu/Aristotle/soul.3.iii.html).

**Aquinas.** *ST* I q.14 a.1 ad 1 explicitly invokes q.4 a.2 before removing
creaturely imperfections from divine predication. In q.14 a.2, especially
ad 2–3, immanent intellectual activity is distinguished from transition out
of an imperfect condition; assimilation to an intelligible object is scoped
to an intellect sometimes in potency. This supplies an affirmative account
of cognition without identifying it with acquisition. It is not independent
support for causal preexistence, and article 2 already assumes divine intellect.
Its self-knowledge account cannot be reversed into a proof that an otherwise
noncognitive source has intellect. [Question 14](https://www.newadvent.org/summa/1014.htm).

These readings narrow the recorded possible-intellect objection to purity.
They do not demonstrate either unreceived cognition or universal reception.
The earlier unrestricted enumeration objection is already treated by
`PurityCriteria.enumerativeRuleOvergeneralizes`: a rule promoting every feature
of all familiar instances to constitutive status would promote their finitude
too. The present source audit supplies the previously unexamined scope check;
it does not re-prove that reference-class result.

## The first-person case: warrant, content and causal conditions

**Burge's affirmative account.** Tyler Burge, “Our Entitlement to
Self-Knowledge,” *Proceedings of the Aristotelian Society* 96 (1996),
pp.91–116, especially pp.92–98, gives a positive account of selected
self-verifying thoughts. The subject must understand the thought; its
self-verifying character is not yet a complete account of epistemic warrant.
He distinguishes a warrant's environmental neutrality from the conditions
enabling or individuating its content, explicitly allowing relevant perceptual
and causal relations. Thus his account supports a nonobservational route to
self-knowledge while leaving those dependencies in place. It supplies no
inference to metaphysical unreceivedness.
[Author-hosted primary text](https://philosophy.ucla.edu/wp-content/uploads/2018/08/Burge-1996-Our-Entitlement-to-Self-Knowledge.pdf).

**Macdonald's rival account.** Cynthia Macdonald, “Shoemaker on Self-Knowledge
and Inner Sense,” *Philosophy and Phenomenological Research* 59(3) (1999),
pp.711–738, especially pp.712–714 and 732–736, argues for a
quasi-observational account of cogito-type self-knowledge. Epistemic directness
is distinguished from causal directness. She argues that a reflective thought
may require a content-matching first-order thought without being identical to
it; the first-order thought can occur without that reflection. Her proposed
account concerns content-aware self-knowledge, not a machine's correct
self-report. It is a substantive, contested philosophical proposal, not an
empirically established case of every reflective act receiving information.
[University-hosted primary text](https://pure.manchester.ac.uk/ws/files/20847111/POST-PEER-REVIEW-PUBLISHERS.PDF).

The live distinction involves four coordinates: the subject, the cognitive
act, what the act is about, and any productive or informational contributor.
A self-ascription can be about the subject and its thought; that does not make
the subject, the first-order thought and the reflective act interchangeable.
An act's epistemic warrant can also omit a premise about its causal history
without eliminating that history. This is the concrete failure mechanism for
the proposed shortcut from self-directed, immediate knowledge to absence of
reception. The canonical event result establishes only the structural part;
the primary debate gives a reason to investigate its cognitive application.

The strongest affirmative reply concerns constitutive self-presence: perhaps
the grasp is already present to its subject within the act itself, without a
separate monitoring act. Burge supplies a substantive account in this vicinity.
Even granting it, however, the content's acquisition or the act's constitution
can remain dependent. A further argument must identify which dependence is
excluded and why it is incompatible with that very self-presence. Conversely,
Macdonald's proposal about some reflective cases cannot establish that every
apprehension needs a distinct receiving act. Neither account establishes
complete self-comprehension of an ultimate source's essence.

## A present self-ascription and its actualizer (2026-11-30)

The selected case is a competent person's current, content-aware self-ascription
while entertaining the proposition that writing requires concentration: the
person understands that content and correctly thinks that they are entertaining
it. Actual grasp is an explicit first-person
experience or testimony premise. The publications analyze such performances;
they supply no controlled deletion experiment. Neither a formal assignment nor
an accurate machine report establishes that premise.

**A positive account of the particular connection.** Burge's *Self and
Self-Understanding*, Lecture III, section V, pp.206–209, distinguishes using a
content from representing that use. In the pure cogito, content and the very
instance of entertaining it are present within the reflective act, without
memory. On p.209 he denies that their preservation depends on a causal link
between the item understood and the understanding. His contrast with
self-ascribing a judgment also preserves the difference between entertaining
and assenting. This is a proposed cognitive constitution, not merely a
calculation of self-report truth conditions.
[Author-hosted text in *Cognition Through Understanding* (2013)](https://philosophy.ucla.edu/wp-content/uploads/2016/08/Burge-Self-and-Self-Understanding.pdf).

The removal test must specify its target. A proposed account requiring a
separately preceding thought to transmit its content faces this positive
alternative. Removing actual content-use instead removes the selected
apprehension; retaining words does not repair it. Likewise, changing a judgment
into mere consideration preserves less than the entire original act. These
are assessments under the respective cognitive interpretations, not observed
interventions or demonstrations of a reception-free bearer.

The strongest reply remains substantive. Macdonald, pp.733–734 of the paper
cited above, grants the consequence of Burge's single-act construal while
disputing its uniqueness or superiority. Reflection on an antecedently present
state and memory support distinct-act accounts; rational content matching can
coexist with causal connection. Aquinas's account of human reflection
(q.87 a.3, below) is also a distinct-act account. Those cases do not by
themselves establish compulsory mediation in the selected present construction.

**The condition of the whole act.** Aristotle, *De Anima* II.5,
417a21–417b28, distinguishes acquiring knowledge from exercising it; exercise
is not ordinary destructive alteration. The universals enabling intellectual
exercise are already possessed, unlike the external sensible required for
current sensing. This gives positive support for distinguishing acquisition
from exercise, without making the possessed competence unreceived.
[Book II, Part 5](https://classics.mit.edu/Aristotle/soul.2.ii.html).

Aquinas, *ST* I q.87 a.1, especially the body and ad 3, makes this human
intellect cognizable through its actual operation and the species actualizing
it. Article 2, body and ad 2–3, distinguishes the form **by which** the subject
knows from an object known. Article 3 bears on the same-act question in two
ways:

- *Human reflection: distinct acts.* The body orders human knowledge: first the
  nature of a material thing, then the act by which it is known, and through
  that act the intellect itself. Ad 2 states that the act whereby the intellect
  understands a stone is distinct from the act whereby it understands that it
  understands a stone. The intellect itself is known *through* its act, not
  through a separate information donor. Ad 3 denies that the intellect
  understands through an organ's material alteration, so the sensory model on
  which one power perceives another's act does not carry over. This
  distinct-act thesis therefore does not by itself impose an inter-act causal
  transfer.
- *The angel: one act.* The body says the angelic intellect "is not its own act
  of understanding", unlike the divine intellect, yet understands its essence
  and that it understands "by one and the same act". For Aquinas, then,
  same-act self-knowledge occurs in an intellect that is not its own act. This
  further supports the first finding: same-act immediacy does not establish
  unreceivedness.

The account therefore concerns actualization of an intellectual capacity, not
simply information passing between two events.
[Question 87](https://www.newadvent.org/summa/1087.htm).

Deleting this subject's content-determining competence with no replacement
removes this realization of grasp. Merely asserting the same competence after
deleting its basis has not explained a replacement. This reply survives the
absence of a separate monitoring event, but it does not show that every
realization of the positive intellectual determination is receptive. The
generic reference-class inference is already tested by
`PurityCriteria.enumerativeRuleOvergeneralizes`.

**The own-form alternative was also tested.** In q.87 a.1, the relevant
presence is the mind as principle of an actual intellectual operation. In
q.14 a.2, own-form self-knowledge concerns an already intellectual bearer.
Q.14 a.1 supplies a separate positive argument from immateriality and amplitude
for other forms; it is not simply omitted or dismissed as circular. The
present case, however, supplies no new reason why a noncognitive foundation's
own form has the cognitive role that this argument requires. Being intelligible
and being understood by this very bearer remain different claims. A habit or
species is not the total efficient giver of `191395d0`, so its role supplies
no counterexample to that premise.

The actual Lean dependencies confirm this boundary.
[`intrinsicSelfKnowledgeFromImmanentPrimaryForm`](../../TruthCore/Results/Causality/IntentionalExemplarExtension/Solution.lean)
obtains intellect from the open immateriality reading, and actual understanding
from capacity, exercise-or-potency and pure act, before applying the immediate
form and self-aboutness premises. Its complete type retains additional
noncomposition and species-identity commitments. It is not an inference
from noncognitive self-presence; none of its simplicity inputs is used here.
The narrower
[`ObjectiveEminence.eminentFormApprehendedIfActual`](../../TruthCore/Results/Causality/IntentionalExemplarExtension/Solution.lean)
does not require simplicity, but requires actual formal understanding and the
source's own form as immediate cognitive species. This declared transcription
does not derive those requirements from mere objective form-possession.
Recognition `d1fb6414` still needs the generic-to-intentional containment
bridge; criterion `3b40009e` still needs good-general favouring to yield
apprehension. The case supplies neither their value-favouring antecedents nor
independent source uptake.

**What is preserved matters.** The giving theorem above keeps one determination
`k`, then obtains some correct, apprehended and grounded content at each bearer.
Its source content need not equal its recipient content; neither thought-token
identity nor identity of their first-person propositions is proved. This is
not the same preservation question as a reflexive act's relation to its own
content. Reusing that word cannot transport warrant between the two.

Apply the same realization standard to the comparison with shape. Replacing
a material medium while retaining spatial organization can preserve spatial
shape. Removing all spatial organization cannot preserve that determination;
thinking of a triangle does not make the thinker spatially triangular.
Similarly, preserving an output after removing subject-owned content-use does
not preserve apprehension. Neither comparison licenses treating an omitted
condition as dispensable merely because a description omits it.

**Reassessment.** A compulsory extra transfer into a reflective act now faces
a positive, specified alternative. The stronger actualization account survives.
The own-form test reaches the existing cognitive-uptake obligation rather than
an independent passage from noncognitive actuality to intellect. The strongest
A4 account must still explain the recipient's actual grasp; the intellectual
account must identify that positive activity in its proposed source mode.
This neither establishes `Pure wisdom` nor defeats it, and it yields no overall
ranking of the two foundations; its bearing on the reception fork is stated in
the [updated provisional verdict](#updated-provisional-verdict-on-44e39691-2026-11-30).
Successful grasp as a positive achievement was
already recorded in the
[cogito investigation](cogito-esse-1113.md#direct-warrant-local-not-unrestricted-ontological-commitments);
the contribution here is the more specific reception and actualizer test.

## Positive warrant and the strongest noncognitive reply

The positive purity rationale (grasp is distinguishable from error, learning
and temporal search) and the symmetric burdens are stated in
[#2301](https://github.com/moritzbrantner/formal-logos/pull/2301)'s section
"Pure perfection and eminent possession" and are not repeated here. In brief,
A4 can grant genuine recipient understanding without reducing it to syntax,
but must explain what in the recipient's supplied constitution makes the
content actually grasped by this subject; an output specification or an
asserted emergence law alone does not complete that explanation. The
intellectual account must identify grasp in the source's proposed mode;
calling that mode eminent does not answer it.

The realization standard applied to shape above adds one constraint (metabolism,
which requires material turnover, behaves the same way). That grasp is
described without an acquisition mechanism does not establish that every real
realization lacks one. The question is constitutive dependence, not a verbal
permission to subtract whatever prevents the desired conclusion. Increasingly
successful finite cognition does not itself supply an unreceived limiting
instance.

This comparison finds no independently warranted source-intellect conclusion
from self-knowledge alone. It also supplies no substantive refutation of
causal adequacy as a primitive commitment, and no general parity ranking of
the two foundations. A source's ability to produce understanding and its own
possession of understanding remain different claims.

## Which reception Pure excludes

DEF-PURE-PERFECTION (`65e38ffa`) says only that a pure determination involves
"no potency, limitation or reception"; `Pure` is a free parameter with no Lean
declaration fixing the sense. The four senses this note separates map onto the
existing records as follows.

| Sense in this note | Existing record |
| --- | --- |
| 1. Inter-act content transfer (one cognitive event informing another) | Unencoded as reception. `ExerciseContribution.Step` and the `SuppliedInference.constitution` contributor path encode exercised contribution between events, not reception of a form or act. |
| 2. Acquisition or learning (passage from potency) | `InPotency` (DEF-POTENCY `9f874532`, `AdoptedPotency.InPotency`): capacity without actually having, in the same respect. It encodes the prior state; the passage itself is unencoded. It falls under `Pure`'s "potency" clause. |
| 3. Actualization of the whole act by a received competence or species | `ReceivedIn` (`cf4875cb`: a perfection had as received act in a receiving potency) and `ReceptivePotencyTo` (`a67e6214`: potency to an act the recipient may already have). Unlike `InPotency`, both allow the act to be actual (DISAMB `8bb31748`). |
| 4. Source-supplied constitution (A4) | The giving side: `SuppliedInference.constitution` coverage and the efficient total giving of `191395d0`. Its recipient side is `ReceivedIn` only through the open premise `a9036c3c` (a perfection caused in another is received in it); DISAMB `5921354b` keeps giving and receiving apart. |

This note reads the "reception" that `Pure` excludes as sense 3 taken
constitutively: a determination is impure in this respect when every
realization of it is had as act received in a receptive potency. A received
finite realization does not by itself make the determination impure. The
central finding is then exact. Burge's account removes sense 1 for the
selected case; sense 3 remains for the human act; `Pure` concerns sense 3 at
the scope of every realization.

This reading is an analyst-stipulated disambiguation of a stipulative
definition. It is registered as disambiguation
[`7938ca3a`](../../corpus/disambiguations/7938ca3a-c43a-4d89-a1a9-b4f418cba327.json)
(term `RECEPTION_EXCLUDED_BY_PURITY`), which is linked from statement
`44e39691`, DEF-PURE-PERFECTION (`65e38ffa`) and argument `57d42ac6`. It has two senses:

- `_1` is `ReceivedIn` (sense 3), taken constitutively of the determination
  as such;
- `_2` is `InPotency` (sense 2), under the definition's separate "potency"
  clause.

Senses 1 and 4 are not registered as senses: inter-act transfer has no Lean
declaration, and giving is kept apart from receiving by `5921354b`. The record
is a reading choice, not a formal bridge. `RootPerfectionIntellect` takes
`Pure` as a free parameter, and no premise of `57d42ac6` relates `Pure` to
`ReceivedIn`, `ReceptivePotencyTo` or the adopted `InPotency`, so no inference
on this route passes between the senses.
(`ReceptionLimitation.NonRecipientDeterminationsArePure` relates `Pure` to a
recipient predicate elsewhere, as a separate open premise off this route.) A
future bridge from `Pure` to one of these relations must cite the record.

## Updated provisional verdict on 44e39691 (2026-11-30)

[causal-perfection-transfer.md §B](causal-perfection-transfer.md#b-the-reception-fork-as-a-reference-class-comparison)
left `44e39691` at parity on the reception fork. It named two ways to break
the parity. This note runs both.

1. **Does self-aboutness need information transfer?** Not compulsorily, on
   the recorded evidence. For the selected pure-cogito case, Burge's same-act
   account is a positive, specified alternative to inter-act transfer.
   Macdonald's distinct-act rival stays open for reflection on antecedent
   states and for memory, but she does not show that every self-ascription is
   mediated. Aquinas's human account (q.87 a.3 ad 2) is distinct-act without a
   separate information donor. The causal criterion of content (§B,
   candidate 3) therefore does not establish that self-aboutness requires
   transfer. The same evidence does not show that self-apprehension is
   unreceived either: Aquinas's angel has same-act self-knowledge in an
   intellect that is not its own act. So the mode side's "no distinct object to
   receive" consideration answers the transfer criterion for self-apprehension;
   it does not prove purity.
2. **The possible-intellect account, tested on its sources.** De Anima III.4–5,
   ST I q.14 a.2 ad 2–3 and q.87 a.1 scope its receptive account to an
   intellect that is sometimes in potency, and III.5 describes a productive
   intellect as essentially actual. It supports receptive dependence of human
   intellection, not reception in every realization of the determination.

The constitutive side's remaining consideration is whole-act actualization: a
human act of grasp depends on a competence or species that actualizes it. At
the scope of human realizations, that is a substantive point. `44e39691` needs a different scope: purity concerns the determination,
so an objection must show that every realization of it is receptive. The only
recorded extension to that scope is the unrestricted enumerative rule, which
`PurityCriteria.enumerativeRuleOvergeneralizes` refutes. No restricted
criterion showing that actualization by a received competence belongs to grasp
as such, rather than to its finite realization, is recorded. **No substantive
objection to `Pure wisdom` survives at the scope `44e39691` needs.**

**Verdict (provisional).** The reception fork no longer stands at parity; it
tilts toward purity. `44e39691` remains a directly held premise on its prima
facie rationale that grasp is distinct from acquisition, error and search.
Arguments for it would add support but are not required for holding it, and
the recorded objections fail at the required scope. This is a judgment of
relative standing, not an establishment:

- no argument here derives `Pure wisdom`;
- no real unreceived realization of grasp is exhibited;
- the absence of a surviving objection is no proof;
- nothing follows about whether the source possesses wisdom (`d41af47e`, the
  `191395d0` application, `d1fb6414` and `3b40009e` are unchanged).

The verdict would be revised by any of the following:

- a criterion, not reducible to the enumerative rule, showing that
  actualization by a received competence or species belongs to grasp as such;
- an argument with a specified mechanism that every self-ascription, the
  same-act case included, needs inter-act mediation;
- a showing that the positive content of grasp cannot be separated from the
  receptive conditions of its realizations, so that the direct rationale fails.

## Exact blocker, route effect and reopening condition

The relevant open propositions are already typed. `WisdomIsPure` is
`Pure wisdom`; `WisdomSelfCapacity` (`d41af47e`) concerns the same bearer's
capacity, not a power to produce another knower. The preservation application
above needs its independent `Has` realization condition. None is discharged
by the source audit or the first-person case.

The precise blocker is a warranted connection between actual subject-owned
grasp and reception in the sense excluded by `Pure` (sense 3 of
[the mapping above](#which-reception-pure-excludes)). The current
`Apprehends`, `CanHaveForm` and `ExerciseContribution.Step` interfaces denote
different things. Neither inserting an opaque `EpistemicallyImmediate`
predicate nor declaring these relations equivalent would supply that
connection. This is an application and premise-warrant blocker, not an
inability to encode a conditional proposition. No new Lean declaration or
duplicate model is added for this warrant-only slice.

The conditional consumer `57d42ac6-5d9d-48db-b7d9-377870c4679b` and its
successor `01a7d598-60a6-4635-87d5-b9748c473cb0` retain every premise and their
exact meanings. They locate the affected purity premise on the intellect
route; this note uses none of their noncomposition assumptions as warrant.
`fe67d766` remains distinct from `191395d0`: the root-perfection route does
not silently acquire the giving-preservation premise. Recognition `d1fb6414`
and criterion `3b40009e` are untouched. No root premise changes status.

The selected self-ascription now has a specific reception test and an
examined own-form continuation. The deletions examined here either remove
the grasp granted by both accounts or preserve it by supplying a replacement
already described as intellectual. Neither discriminates the
source accounts. The remaining application would have to connect the source's
intrinsic form-presence or formal amplitude to its own actual apprehension,
without assuming source intellect, perfection preservation or an exclusion of
A4's non-composing modes. That criterion may receive cumulative warrant; it
does not need an evidential history wholly separate from the rest of the case.
The inspected accounts do not provide the required new application. This is
the reopening condition for this bounded approach, not an exhaustion of
intellectual purity, the immateriality route or source preservation. Another
same-owner circuit, a noesis switch, or self-verification truth-condition
calculation would repeat completed work.
