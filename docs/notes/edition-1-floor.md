# Edition 1: the floor of meaning and of acceptance

Draft, 2026-12-13. Bar: level 1. It follows the [draft method](../method.md) and supersedes the tables in the [pilot floor](pilot-floor.md). It rests on an inventory of the records for eleven basic propositions and on an independent challenge of the four pilot verdicts. Nothing here is a registered result, and no record or computed status was changed. Analyst formulations; attribution deferred.

What the reviewer read: Streumer's own summary of *Unbelievable Errors*; Gamester, "Nothing Is True" (the objections and replies); Turner, "Ontological Nihilism" (draft, opening and section 8). For change no primary source was read.

## Floor of acceptance

None of the four pilot verdicts stood as worded. Each rival, stated as its defender states it, escaped the self-refutation argument. What survives is narrower.

### Accepted, no price, no conditions

| Proposition | Rival | Check | Level | Why the rival fails |
| --- | --- | --- | --- | --- |
| Something is the case | Nothing is the case | 1 | 2 | "For every p, not p" contradicts itself in one step. Gamester's truth nihilist accepts the proposition. Existing statement: `15c9ec9b`, result `7bcb4ebe` |
| Something occurs | Blank void: nothing occurs at all | 2 | 2 | If it were so, no holding or stating of it would occur. Turner's nihilist rejects the blank void too |
| Some belief has evidential support | No belief has any evidential support | 3 | 2 | The rival leaves nothing in support of the rival. No named defender holds it |
| Something varies across times | No variation of any kind (`cc003313`) | 3 | 1 | Arguing to the rival is a process with stages. The rival has no defender; a tenseless theorist grants the proposition |

### Stronger forms, each needing a comparison

| Proposition | Defended rival | Verdict | Where it stands | Conditions and price |
| --- | --- | --- | --- | --- |
| Some epistemic reason is irreducibly normative | Streumer: no such reasons; the theory is true and cannot be believed | Rival fails check 2 as "cannot be held" | level 2 on a thin reading | Condition: nobody can believe p while believing there is no reason for p (disputed by Lillehammer and Möller). Price: check 6 favours the rival |
| Some truth-bearer has the property of being true | Gamester, Liggins: nothing is true | **Blocked** at checks 5 and 6 | level 1 | The retorsion uses the rule from p to "p is true", which the rival denies on the ground of the Liar. On the paradoxes check 5 favours the rival |
| Some thing exists | Turner: structure without things | Accepted **by comparison**, checks 5 and 6 | level 2 | Condition: a bridge from "a thought occurs" to "something exists". The repository isolates it (`OccurringThoughtIsRepresentedAsExisting`) |
| Something changes in the sense an argument from motion needs | McTaggart (`d908f7a8`) | **Assumed** | level 0 | "Seeming to change is a change in what seems" is invalid: one unchanging state can represent change. The bridge from change to motion is not recorded; only motion to change is |

### Carried over unchanged

Working assumptions: non-contradiction against the dialetheist, contingency of some existence fact, excluded middle where listed. Not evaluated: something concrete exists (`56f68b40`), something is moved (`fbc516c1`), meaningfulness of negation.

## Floor of meaning

"Parameter" means the Lean theorem leaves the predicate open, so the theorem holds for any reading of it and the whole meaning sits in the definition record. "Field" means a declared primitive of a structure.

| Term | Used in | Sense linked | In Lean | State |
| --- | --- | --- | --- | --- |
| epistemic reason | `f56b2ee7`, `38f44eff` | none | parameter | **No definition.** One exists (`02c59c61`) for a different predicate. Agent, believe, content: none |
| true | `f625ad83`, `bff72296` | `cbb0ffe9` | field `trueAbs` | Record names the structure, not the field. Seven senses; two have no Lean |
| is the case | `15c9ec9b` | `295c5c65` (TRUE_6) | definition | **Sound** |
| exists | `43253cd8`, `82441670` | none; the linked record is a bridge | parameter | **No sense linked**, though two exist |
| changes | `bef22027`, `cc003313` | `9bd881c9` (CHANGE_2) | parameter | The record points at McTaggart's thesis, not at the predicate |
| negation | `c425f0c5`, `e5097538` | stated only in a disambiguation | Lean `¬` | **The rival's negation is not represented.** A second sense exists and is not linked as the rival |
| contingent | `ef6ba28b` | `0671e02a` | definition | **Sound.** One sibling record carries three labels |
| existence fact | `ef6ba28b`, `a96fb7a4` | none | field `Arena.exist` | **No definition** |
| excluded middle | `ee4ab504` | `d8e2ed12` | definition | Sound. The intuitionist rival uses a different sense (an assertion policy) and links nothing |
| concrete | `56f68b40`, `041d5260`, `a96fb7a4` | `008cb21a` (CONCRETE_6) | parameter | The record names `HasEsseInRe`; Lean never supplies it. Two labels for one sense |
| moved | `fbc516c1` | `a7904c82` (MOTION_1) | field | Record and disambiguation name different Lean declarations |
| meaningful | `3f979107`, `afa7a288` | two senses at once | parameter | No single sense chosen |
| explains | `a96fb7a4` | `179d4557` (three labels) | parameter | The record names a different predicate from the one used. Ancestor: no definition |

**Three rivals deny a different sense from the proposition they oppose:** McTaggart (his denial is in another sense of change), the dialetheist (stated with the negation he rejects), the intuitionist (an assertion policy, not the logical principle). Under the method these are not yet rivals of those propositions.

Twelve exact repairs are listed in the inventory. They fall into four kinds:

- link an existing sense: exists, negation, the excluded-middle disambiguations, concrete, explains;
- write a missing definition: epistemic reason, existence fact, ancestor, the `Changes` predicate;
- restate a rival in its own sense: dialetheism, McTaggart, intuitionism;
- remove a clash: one record with three labels (two cases), two labels for one sense, two Lean names for one sense.

## What is established

- Four propositions are accepted with no price and no conditions. They are thinner than the pilot claimed.
- "Some thing exists" is accepted by comparison, on one stated bridge.
- Of the thirteen load-bearing terms, three have a sound floor of meaning today. For six the Lean predicate is open and the record is missing or points elsewhere.

## What this shows about the method

1. **A retorsion always uses a bridge.** From reason to belief, from p to "p is true", from occurrence to existent. A fail must list its bridges, and the verdict is conditional on them.
2. **Check 2 shows that an answer cannot be held. It does not show that it is false.** Streumer grants the first and denies the second. The method is about what to hold, so the result counts, but floor items must not enter Lean as premises proved true.
3. **Check 3 has two readings.** No reasons, or no reliable process. They come apart.
4. **A rival has to be worded as its defender words it, in the corpus's senses.** In three of four cases the recorded rival was weaker than the defended one.
5. **Meaning comes before acceptance.** Where the Lean predicate is an open parameter and no definition is linked, a verdict has nothing fixed to be about.

## Sources still wanted (#497)

An agent's source requests from [2026-11-05](https://github.com/moritzbrantner/formal-logos/issues/497#issuecomment-6661410897) for the owner-approved floor items F1, F3 and F6 (#1007), and from the same day's [defence ranking](https://github.com/moritzbrantner/formal-logos/issues/497#issuecomment-6659812236). They are navigation for whoever selects these questions. No text below is pinned by this list, and the owner's approval of F3 and F6 does not depend on one (their records say so).

- **F3, something changes (`bef22027`).** Wanted: a pinned assertion that something changes in the general sense of `DEF-CHANGE-GENERAL` (some characteristic, quality or relation, thoughts included). Aquinas' *aliqua moveri* states motion as reduction from potency to act, and Aristotle's κίνησις texts (*Phys.* I.2, 185a12-14; VIII.3) state motion. Candidates: Broad, *Examination of McTaggart's Philosophy* II (1938); Moore's replies on time; or a passage of McTaggart's own that grants change as appearing. The last would be a rival concession, not a stating claim. Aquinas and Aristotle do not serve as they stand: taking their motion for change in this general sense is a reading step that neither source states. McTaggart is partly pinned: claim `4d2237a9` (*The Nature of Existence* II, §§506, 511, 516–517, with §316) supports statement `32730921`, on which there are appearings and no appearer, as such, changes. That grants the appearance of a temporal universe, not a change, so it does not fill the request by itself.
- **F3, the Parmenides rival.** Parmenides fr. 8 (DK 28 B8, 26-41, "unchanging"), so that the rival can be attributed.
- **F6, there are epistemic reasons (`f56b2ee7`).** Cuneo, *The Normative Web* (OUP 2007), for the core parity argument (ch. 1 and chs. 3-6); a bibliographic span is enough. Streumer, *Unbelievable Errors* (OUP 2017), for the rival at full strength, with locators for two theses: (a) the global normative error theory, which covers epistemic reasons; (b) his claim that we cannot believe it, together with his denial that this makes it false.
- **F1, the dialetheic rival.** Hegel, *Wissenschaft der Logik* II, "Der Widerspruch", Anm. 3. The rival is recorded unattributed until a passage is pinned. Two records exist: `e5097538` states it with Lean's own negation (NEGATION_1), which a dialetheist does not mean, and `01608830` states it with NEGATION_2, where a content and its negation can both hold. A pinned passage has to be read against both before it is attached to either.
- **Defence ranking.** To record open alternatives: Scotus, *QQ. Metaph.* IX q.14, on virtual act (the source is registered, no passage is pinned); and a text by a rival on divine simplicity stating that what has esse other than its essence is composite. The ranking also asked for Durandus, *In Sent.* II d.1 q.5, on mere conservation. That is no longer wanted: the question is pinned (`39ad946a`) and read in [actuality-esse-research.md](actuality-esse-research.md#durand-on-one-action-and-two-causes).
