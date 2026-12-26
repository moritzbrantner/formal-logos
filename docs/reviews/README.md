# Committed reviews

Every independent semantic challenge, re-check and delta review of a PR lives
here, one file per reviewed PR (owner direction, 2026-12-10). Earlier reviews
were written to scratch files outside the repository and lost, so later
workers met the same cruxes again. The procedure is in the
[systematic corpus loop](../systematic-corpus-loop.md#committed-reviews).

## Format

`docs/reviews/pr-NNNN.md` (the PR number, zero-padded to four digits) starts
with a front matter block of `key: value` lines, then the review:

```text
---
pr: 2421
title: <the PR title>
kind: full | summary
reviewed: <each reviewed head, with its round: challenge, re-check, delta>
reviewer: <role: independent semantic challenger, model where known>
verdict: <the final verdict word, with the round it belongs to>
repairs: <what was repaired after the last round, re-checked or not; merged head and date>
records: <eight-digit id prefixes of the corpus records the PR changed, comma-separated>
---
```

- **Body.** The reviewer's report, verbatim. A re-check or delta review is
  appended to the same file after a `---` line, newest last, with its own
  heading (`# Re-check of …`, `# Independent semantic challenge: PR #N delta
  …`). Local file-system paths become repository-relative paths or worker
  clone names.
- **`kind: full`** is the reviewer's own report. **`kind: summary`** keeps only
  what a merged PR body or comment said about a report that was lost; its body
  says "Summary only; full review lost". The 2026-12-10 backfill extracted
  these from merged PRs whose bodies or comments mention a semantic challenge;
  its `reviewed` and `verdict` fields are read off the extracted text and may
  be imprecise, so read the text.
- **Ids.** Name records by full uuid or by the first eight hex digits of the
  uuid, as review prose usually does, and use the corpus's sense labels
  (`EMINENT_4`, `CAUSE_2`). `truth reviews check` (preflight and CI) checks the
  front matter, and the table below fails to render when a file lacks a column
  field.

## Retrieval

`truth reviews ID…` lists the review files that name a record (full uuid,
eight-digit prefix or legacy id) with the matching finding lines and their
section headings, and marks the files whose PR changed the record. The same
block ends `truth context`, `truth dossier` and `truth related`; `truth brief`,
`truth semantics` and `truth lexicon show` include it too, reaching the
definitions and disambiguations a target links and the definitions those link
(ranked after direct hits), and `truth lexicon check --base` names the reviews
of every entry whose senses or forms a change touches and of every sense such a
change attaches. A finding
is a reviewer's judgment at the reviewed revision, not a proof, status or
warrant: build on it or say why you depart from it.

## Index

<!-- BEGIN GENERATED: docs/reviews table pr=PR kind=Kind verdict=Verdict title=Title -->
| PR | Kind | Verdict | Title |
|---|---|---|---|
| 925 | summary | not stated | [Causality] Compose complete-cause cover with underived-source witness |
| 929 | summary | not stated | Map transcendental foundations with inquiry and agency countermodels |
| 1022 | summary | not stated | Lean module system wave 1: converter, levels 0-2 (397 files), new-file policy |
| 1023 | summary | not stated | Lean module system wave 2: the rest of the library (852 files) |
| 1098 | summary | REJECTED (extracted) | Certify a supplemented worldwise composite P2 P3 survivor |
| 1155 | summary | not stated | Expose universe-cause actuality scope and an explicit trilemma |
| 1162 | summary | not stated | Weaken goodness coverage to correct-account support and persist 79 use dispositions |
| 1163 | summary | not stated | Type the per-se and historical series distinction |
| 1364 | summary | not stated | Clarify the research loop and provisional judgments |
| 1366 | summary | not stated | docs: sharpen semantic review and parallel research |
| 1367 | summary | REPAIR (extracted) | Origin interface for the tolerance rival; where actual-world Euclidean access differs from global |
| 1369 | summary | not stated | docs: internalize research repair and separate concurrent targets |
| 1379 | summary | not stated | Prove contractive borrowed-power obstruction, finite input paths and network controls |
| 1383 | summary | REPAIR (extracted) | Foreknowledge: selected truth-profile discrimination and causal bridge boundaries |
| 1385 | summary | not stated | Observer-selection factorization and measurable evidence invariance |
| 1386 | summary | ACCEPT (extracted) | Distinguish dissipative work from conservative maintenance in ACT-POWER |
| 1387 | summary | ACCEPT (extracted) | Check form selection and reference-ground controls for #1380 |
| 1388 | summary | not stated | Implement fixed-initial history joint controls and configuration branch (#535) |
| 1389 | summary | REPAIR (extracted) | Investigate moral authority through agency and impartiality controls |
| 1390 | summary | ACCEPT (extracted) | Certify revision uptake controls and refine installed-standards objection |
| 1400 | summary | not stated | Investigate what distinguishes coherent metaphysical systems |
| 1402 | summary | ACCEPT (extracted) | Research active-power sufficiency and joint task feasibility (#1392) |
| 1403 | summary | REJECTED (extracted) | Separate Ross issued guidance from single-content consequences |
| 1404 | summary | REJECTED (extracted) | Revelation: positive evidence without global source classification |
| 1405 | summary | not stated | Defend and challenge the local victim-interest-to-reason bridge |
| 1406 | summary | ACCEPT (extracted) | Distinguish intervention dependence from causal ancestry (#1399) |
| 1407 | summary | not stated | research: test affected justification through authorization and rescue |
| 1408 | summary | not stated | Induction: certify polynomial identifiability and coordinate dependence |
| 1409 | summary | not stated | Investigate whether essential power can ground existential dependence |
| 1411 | summary | ACCEPT (extracted) | Sleeping Beauty: certify measure conflicts and separate update warrant |
| 1412 | summary | ACCEPT (extracted) | Research divine assertion truth through explicit normative and cognitive routes |
| 1413 | summary | ACCEPT (extracted) | Sleeping Beauty: test reflection and competing accuracy objectives |
| 1414 | summary | ACCEPT (extracted) | Preserve individuated contents in divine assertion truth routes |
| 1418 | summary | ACCEPT (extracted) | Formalize moral supervenience strength and competence boundaries |
| 1419 | summary | ACCEPT (extracted) | Sleeping Beauty: assess epistemic units and duplication invariance |
| 1420 | summary | ACCEPT (extracted) | Formalize personal identity fission and symmetric selection boundaries |
| 1421 | summary | ACCEPT (extracted) | Assess divine assertion responsibility and the nondeceptive-alternative reply |
| 1422 | summary | not stated | Integrate 22 self-refuting and self-undermining propositions |
| 1423 | summary | ACCEPT (extracted) | Formalize paired correlated-report corroboration and positive countermodels |
| 1425 | summary | REPAIR (extracted) | Assess cognitive defect, actual intellectual perfection and assertion accuracy |
| 1426 | summary | ACCEPT (extracted) | Test form/body mate stability and reconstruct resurrection identity conditions |
| 1431 | summary | ACCEPT (extracted) | Clarify Comparator and NanoDa report dependence and assurance scope |
| 1432 | summary | ACCEPT (extracted) | Correct instrumental-reason scope in moral realist consistency claims |
| 1434 | summary | REPAIR (extracted) | Assess #355's immaterial-intellect warrant and reconcile delivered grade route |
| 1435 | summary | ACCEPT (extracted) | Reconcile old #310 attenuation item with delivered proofs |
| 1436 | summary | ACCEPT (extracted) | Advance #327 life criterion with reciprocal regeneration and event-persistence boundaries |
| 1437 | summary | REPAIR (extracted) | Assess divine operation identity and externally directed accuracy |
| 1438 | summary | REPAIR (extracted) | Clarify numerical matter and organismic continuation in identity research |
| 1441 | summary | REPAIR (extracted) | Clarify Plotinian supra-noetic rival for OLD355 intellect warrant |
| 1442 | summary | REPAIR (extracted) | Investigate retained dormant catalytic capacity for life criterion |
| 1443 | summary | ACCEPT (extracted) | Research: reconcile Koons patchwork evidence and sharpen ACT-TRANSFER |
| 1444 | summary | ACCEPT (extracted) | Trace contingency-to-reception warrant for necessary underived being |
| 1445 | summary | ACCEPT (extracted) | Assess warrant for whole-series explanation against defeasible explanatory power |
| 1446 | summary | not stated | Research moral supervenience and directed authority through substantive source claims |
| 1448 | summary | REPAIR (extracted) | Research collective existential foundation beyond local self-production |
| 1449 | summary | ACCEPT (extracted) | Research: assess independent warrant for modal causal opportunity |
| 1450 | summary | ACCEPT (extracted) | Research: test constitutive existence against instrumental routing |
| 1451 | summary | ACCEPT (extracted) | Assess the necessary-root to pure-act bridge against intrinsic capacities |
| 1452 | summary | ACCEPT (extracted) | Investigate real-definition warrant for necessary concrete possibility |
| 1454 | summary | REPAIR (extracted) | Assess eternal-truth warrant for a concrete foundation |
| 1458 | summary | ACCEPT (extracted) | Model divine love from causal goodness through open volitional bridges |
| 1462 | summary | ACCEPT (extracted) | Modal spine: register the join-to-stage-two composition after a sense-link cleanup |
| 1463 | summary | not stated | Modal spine A3′: price the endless-past and never-generated horns of the initial-state view |
| 1464 | summary | ACCEPT (extracted) | Weaken founded coming-to-be to begun coming-to-be for spine premise A3 |
| 1465 | summary | ACCEPT (extracted) | J2 of the modal join: derive from no novel edge, coverage routes, mutual-support price |
| 1469 | summary | REPAIR (extracted) | Genuine Grim Reaper patchwork premise for A3′; Reaper objection audit |
| 1471 | summary | ACCEPT (extracted) | J1 of the modal join weakened to its selected-world instance |
| 1472 | summary | not stated | Audit stage-two spine rivals against the substantive objection standard |
| 1473 | summary | not stated | Metric Grim Reaper: spaced stations give metrically finite populated pasts |
| 1474 | summary | not stated | Define the classical attributes from Dei Filius ch. 1; derive stage-two sufficiency from named bridges |
| 1477 | summary | not stated | Dei Filius vivus: LIVING_1 from pure act through LIVING_2 and a restricted sense bridge |
| 1478 | summary | ACCEPT (extracted) | Modal spine A2: inert emptiness from two grounding principles; objection and warrant audit |
| 1479 | summary | not stated | Restrict the Dei Filius living route's self-operation premises to beings with the nine |
| 1481 | summary | ACCEPT (extracted) | Derive the nine's immanent operation from intellect as an exercised capacity of a pure act |
| 1482 | summary | not stated | Ground the perfection-transfer support cycle through nonuniversal transfer |
| 1483 | summary | not stated | Type the Dei Filius lord and most-blessed attributes from the nine |
| 1492 | summary | ACCEPT (extracted) | Type the Dei Filius immense and incomprehensible attributes from the nine |
| 1493 | summary | REJECTED (extracted) | Type sustaining vs originating causation of being; connect it to immensity and A2ab |
| 1502 | summary | not stated | Research moral–epistemic parity bridge and functional error-theory alternative |
| 1503 | summary | not stated | Type concurrent actualization, the crux of the existential-inertia dispute |
| 1504 | summary | ACCEPT (extracted) | Type CREATURE_1/CREATURE_2 and derive the caused-esse-is-received bridge through the Fourth-Way maximum |
| 1510 | summary | not stated | Type comprehension by degrees of act, knowability and knowing; derive the q.12 a.7 bridge |
| 1515 | summary | not stated | Graded foundation: AGWF and J2 from a rigid well-founded grade of being |
| 1516 | summary | not stated | Decompose the esse-cause bridge; ladder of nothing gives what it does not have |
| 1525 | summary | not stated | Classical-root composition with act priority at a first being |
| 1526 | summary | REPAIR (extracted) | Research: justify no-self-origination with existing existential-production result |
| 1529 | summary | REPAIR (extracted) | Act priority at a first being from Metaphysics Theta.8: substance and plenitude routes, rival controls |
| 1530 | summary | not stated | Closed grounding collections: the join needs only rootedness, not well-founded grounding (#310) |
| 1533 | summary | not stated | Research category: parity challenges and justified exceptions |
| 1572 | summary | not stated | research: test making, reliance responsibility and rescue urgency (#1505) |
| 1573 | summary | not stated | Certify possession-only motion and causal ascent; reconcile transfer consumers |
| 1574 | summary | not stated | research: compare patient rights and guardian/stranger authority |
| 1575 | summary | not stated | research: certify CCR finite-root-access and borrowed-reality decomposition |
| 1576 | summary | not stated | research: isolate underived-root transport warrant |
| 1577 | summary | REJECTED (extracted) | Research checkpoint: intentional creation bridge and emanation rival |
| 1581 | summary | not stated | docs: align research worker ownership with the updated work loop |
| 1591 | summary | REPAIR (extracted) | Research: audit independence-to-separability bridge and exact God support |
| 1592 | summary | ACCEPT (extracted) | Investigate support for nine shared God-existence premises |
| 1597 | summary | ACCEPT (extracted) | Distinguish essential existence, intrinsic explanation, and modal co-requirement |
| 1599 | summary | ACCEPT (extracted) | Certify the difference of strength registrations (#1598): tooling and first batch |
| 1600 | summary | ACCEPT (extracted) | Formalize strict-grounding route for nonmutual existential dependence |
| 1601 | summary | ACCEPT (extracted) | Investigate intrinsic existence reasons with typed explanatory controls |
| 1602 | summary | REPAIR (extracted) | Formalize Aquinas SCG I.22 necessary-esse and contingent-conjunction distinction |
| 1606 | summary | ACCEPT (extracted) | Link Oppy's fixed initial history to possibility transfer (#1588) |
| 1607 | summary | ACCEPT (extracted) | Derive the classical root's PURE_ACT_1 from simplicity via composition (#1603) |
| 1611 | summary | ACCEPT (extracted) | Street's dilemma extended to epistemic reasons: tracking failure, realist self-application, survivors (#1585) |
| 1612 | summary | ACCEPT (extracted) | Separate reflexive existence-requirement from strict dependence for being (#1593) |
| 1614 | summary | ACCEPT (extracted) | Esse-cause priority through actual grounding, without modal separability (#1604) |
| 1617 | summary | ACCEPT (extracted) | Preface paradox: shared versus local error, cross-checks and coverage-explicit elimination (#1584) |
| 1618 | summary | ACCEPT (extracted) | SCG I.22 n.4 second case and the dependence sense of per se necessity (#1608) |
| 1624 | summary | ACCEPT (extracted) | Connect existential dependence to simple priority via actual grounding (#1590) |
| 1625 | summary | ACCEPT (extracted) | Quantify Enoch's third-factor reply: union bound, binary sharpness, hard-case concentration (#1586) |
| 1627 | summary | ACCEPT (extracted) | Register the self-edge origin bridge as the weak sibling for no-self-origination (#1610) |
| 1630 | summary | ACCEPT (extracted) | research: isolate the sustaining-esse H cut and SCG I.22 causal horns |
| 1631 | summary | REPAIR (extracted) | De ente c.3: what turns 'not self-produced' into 'from another' (#1629) |
| 1634 | summary | ACCEPT (extracted) | Reconstruct De ente c.3 as one first being whose esse is its essence (#1628) |
| 1636 | summary | not stated | De ente first source at the root interface; per se split of the regress premise (#1635) |
| 1637 | summary | not stated | Type efficiency of esse-causes; align q.3 a.4 prose with its types (#1633) |
| 1640 | summary | not stated | Type efficient priority at no-component-first-being: efficient sibling of 358d8c6e (#1633) |
| 1646 | summary | REPAIR (extracted) | Develop five connections across function, content, agency and common ground |
| 1705 | summary | REPAIR (extracted) | Clarify what evidence–incentive separation establishes about epistemic authority |
| 1706 | summary | not stated | Distinguish understanding's personal benefit from epistemic authority |
| 1708 | summary | not stated | Assess end-independent favoring and its limited epistemic application |
| 1709 | summary | not stated | Test received-being and concurrent giving in an existence-only case |
| 1720 | summary | REPAIR (extracted) | Develop source-reduction and essence replies; audit evil and hiddenness |
| 1749 | summary | REJECT (extracted) | Research moral governance as a source-level intellect and will route (#1747) |
| 1750 | summary | not stated | research: same-source witness identities and local-teleology root intellect (#1731) |
| 1754 | summary | not stated | Current cluster assessment: causal perfection transfer (#1751 slice 2) |
| 1755 | summary | not stated | Assemble veracity content routes and register the q.20 love route (#1732) |
| 1759 | summary | ACCEPT (extracted) | Current cluster assessment: q.44 participation route and numerical unity (#1751 slice 3) |
| 1760 | summary | not stated | Elevate the modal-spine legacy cluster to current standards (#1751, slice 1/3) |
| 1762 | summary | not stated | Elevate the eternity-dependence legacy cluster to current standards (#1751, slice 2/3) |
| 1763 | summary | not stated | Elevate the immaterial-intellect legacy cluster to current standards (#1751, slice 3/3) |
| 1772 | summary | ACCEPT_QUALIFIED (extracted) | Bottom out the prima via degrees and participation: cluster assessment of 22 leaves (#1751, lane D) |
| 1781 | summary | not stated | C* in the holding (actualization) sense: one-way reduction to concurrent actualization; section 8 C* derivations certified |
| 1782 | summary | not stated | Sustaining vs existential inertia: esse-dependence sibling, onset/parity, the rival's itemised price |
| 1785 | summary | not stated | Present-tense receipt and correlativity: the sustaining crux restated on each sense |
| 1786 | summary | ACCEPT (extracted) | Total-holder repair of the holding per se link and the holding pure-act step |
| 1796 | summary | not stated | Add truth discover: Duper + lean-auto discovery engine (#1784) |
| 1798 | summary | not stated | Relational receipt after ST I q.45 a.3: a real relation to the giver does not reach present giving |
| 1803 | summary | not stated | Horizontal support for concurrent actualization: momentary PSR and time symmetry |
| 1804 | summary | ACCEPT (extracted) | Research thinking-source warrant and rational participation |
| 1806 | summary | not stated | Research: whole-history existence requires an explicit actuality input (#1801) |
| 1807 | summary | REPAIR (extracted) | Factor governor intellect at an actual root and attach GOD_4 witness (#1793) |
| 1808 | summary | ACCEPT (extracted) | Test unrestricted-future rational confidence against its own norm |
| 1809 | summary | ACCEPT (extracted) | Prove law-schedule chaos under unrestricted future admissibility |
| 1813 | summary | ACCEPT_QUALIFIED (extracted) | Weaken the maximal-cause GOD_4 route to universal-only perfection transfer |
| 1826 | summary | not stated | Sense-tag Fourth Way primitives for discovery; add GradesFrame and the MORE disambiguation |
| 1843 | summary | not stated | Agent-guided discovery pilot: blueprint recipe, Fourth Way diagnosis and a maximum-first route |
| 1851 | summary | ACCEPT (extracted) | Audit q.3 composite-union bridge with genuine proper-part countermodel |
| 1853 | summary | not stated | Type Zeno motion and bisection controls with Mathlib (#338) |
| 1854 | summary | ACCEPT (extracted) | Type finite-prefix actual station compatibility and countable Reaper recombination |
| 1855 | summary | ACCEPT (extracted) | Distinguish formal cognitive effects from eminent first-source perfection |
| 1856 | summary | ACCEPT (extracted) | Test Arrival B with a real concurrent being-giving cause and modal countermodels |
| 1857 | summary | ACCEPT (extracted) | Connect contingent-spacetime grounding to an unlocated necessary root |
| 1861 | summary | not stated | Make finite-time operation counts conditional on indexed local finiteness (#1859) |
| 1863 | summary | ACCEPT (extracted) | Connect strict self-giving to the Second Way causal-priority proof |
| 1865 | summary | not stated | Plantinga-style modal possibility and same-bearer compatibility checkpoint (#1864) |
| 1866 | summary | not stated | Test subsistent wisdom as a source of intrinsic self-understanding |
| 1870 | summary | REPAIR (extracted) | First Way's own mover as necessary: same-witness causal, potency, essence-esse and grounding routes |
| 1871 | summary | REPAIR (extracted) | Investigate complete existential supply and source-free esse cycles (#1724, #1616) |
| 1872 | summary | REPAIR (extracted) | B2 against brute contingency: support options, rival price, symmetric parity |
| 1873 | summary | not stated | Test same-source exemplary knowledge and non-deficient appetite |
| 1874 | summary | REPAIR (extracted) | Separate finite recombination from infinite-history closure (#1867) |
| 1875 | summary | REPAIR (extracted) | Discriminate contingent creation from necessary source and output totality |
| 1876 | summary | REPAIR (extracted) | 13-slot profile schema: targeted admissibility and actual GOD_4 bearer (#1864) |
| 1877 | summary | ACCEPT (extracted) | Research: received esse and the First Way's necessity bridge |
| 1878 | summary | REPAIR (extracted) | Discriminate unique borrowed supply from actual underived input (#1724, #1616) |
| 1879 | summary | not stated | Reconstruct immanent self-presence from actual intellect and subsistent form |
| 1880 | summary | ACCEPT (extracted) | Interpreted divine profile and same-source compatibility discriminators (#1864) |
| 1881 | summary | REJECTED (extracted) | Received esse: two explicit routes to an actual distinct giver, and R1 participation assessment |
| 1882 | summary | not stated | C1: totality esse-cause route, Hume–Edwards rival and provisional foundation judgment (#1724, #1616) |
| 1883 | summary | ACCEPT (extracted) | Test state-indexed holistic selection versus existentially productive source (#1724, #1616) |
| 1884 | summary | not stated | C2: why contingency requires receptivity or prior reception — power-grounded route to the First Way mover's necessity (#1870 follow-up) |
| 1885 | summary | ACCEPT (extracted) | C3: same-world modal inertia versus concurrent esse-giving (#1616, #1801) |
| 1886 | summary | ACCEPT (extracted) | C3: beginningless sustained esse without origination or modal necessity |
| 1890 | summary | ACCEPT (extracted) | C5: complete the same-source profile conditionally; test essentiality gap (#1864) |
| 1891 | summary | ACCEPT (extracted) | ¬C3: necessary origin, existential inertia and complete #1614 priority-bundle test |
| 1892 | summary | ACCEPT (extracted) | C4: Test objective eminent intellectual perfection against simple intrinsic noesis |
| 1894 | summary | ACCEPT (extracted) | Research: synthesize esse, actuality and necessity into competing worldview packages |
| 1895 | summary | ACCEPT (extracted) | ¬C3: test source withdrawal under a fixed no-cessation law (#1801) |
| 1896 | summary | ACCEPT_QUALIFIED (extracted) | #1887: existence in an esse-identical essence — Kant's thesis needs a bridge; crux restated as AN (parity stands) |
| 1898 | summary | ACCEPT (extracted) | C3/¬C3: distinguish inertial foundation from derivative-being inertia |
| 1899 | summary | ACCEPT (extracted) | ¬C3: separate finite-step survival from limit-inclusive existential inertia |
| 1900 | summary | REPAIR (extracted) | Process: recurring semantic defects checklist; automated review is not the semantic challenge |
| 1901 | summary | ACCEPT (extracted) | C2 Step 2: distinguish actual grounding from power-grounded modal absence (#1887) |
| 1902 | summary | not stated | Root routes: modal necessity is load-bearing for 3 of 28; the modal crux for 2; common core of the other 25 |
| 1903 | summary | ACCEPT (extracted) | C2: test joint omission, concrete occupation, and replacement of the foundation |
| 1904 | summary | REPAIR (extracted) | Historical evidence: distinguish fabricated-past underdetermination from scientific warrant |
| 1908 | summary | ACCEPT (extracted) | C2: test the explanatory analogy with infinite regress |
| 1910 | summary | ACCEPT (extracted) | PSR: test contingent-foundation exemptions and determining explanation |
| 1911 | summary | ACCEPT (extracted) | Research #1737: distinguish rational authorship from brute selection |
| 1912 | summary | not stated | C2: Why many creatures can receive existence from one source |
| 1913 | summary | ACCEPT (extracted) | Investigate causal propagation of brute contingency under fixed laws (#1867) |
| 1914 | summary | ACCEPT (extracted) | C2: Formalize when a finite act of existence depends on a distinct giver |
| 1916 | summary | ACCEPT (extracted) | Research PRD: intrinsic perfection of the ultimate existential source |
| 1917 | summary | ACCEPT (extracted) | Research PRD: root-local goodness of the ultimate source |
| 1918 | summary | ACCEPT (extracted) | Research: actuality-to-esse scope and consumer boundaries |
| 1919 | summary | ACCEPT (extracted) | Reconcile source-scoped comparative ascent with the actual giver and recipient |
| 1920 | summary | not stated | Record landed research checkpoints and Astra next tests |
| 1921 | summary | REPAIR (extracted) | Connect particular actualities to their bearer’s received esse |
| 1923 | summary | ACCEPT (extracted) | Identify which actual giver acts through the secondary cause |
| 1927 | summary | ACCEPT (extracted) | Research metaphysical explosion and the containment of arbitrariness |
| 1928 | summary | ACCEPT (extracted) | Honor exact discovery bundles and register reviewed maximality support |
| 1929 | summary | ACCEPT (extracted) | Backfill underfilled discovery rankings through related premises |
| 1930 | summary | ACCEPT (extracted) | Generate checked finite countermodels with unary carrier functions |
| 1931 | summary | not stated | Test whether conservation gives the giver responsibility for the particular effect |
| 1932 | summary | not stated | Trace the giver’s contribution to acquired qualities and real relations |
| 1933 | summary | ACCEPT (extracted) | Research existential inheritance and contained arbitrariness |
| 1939 | summary | not stated | Remove bare and open premise counts from routine progress metrics |
| 1942 | summary | ACCEPT (extracted) | One dependence order: actual-grounding well-foundedness and its inclusion bridges (#1926 phase 3) |
| 1944 | summary | ACCEPT (extracted) | Identify the joint-absence power holder with the actual root (#1926 phase 3) |
| 1945 | summary | ACCEPT (extracted) | Test whether responsibility for an effect identifies who puts its producer to work |
| 1946 | summary | ACCEPT (extracted) | Distinguish supplying a native power from putting its producer to work |
| 1949 | summary | ACCEPT (extracted) | Test nine commitments connecting existential dependence to the classical divine attributes |
| 1950 | summary | ACCEPT (extracted) | Sense splits for the one dependence order: existential per se series and priority in being (#1926 phase 3) |
| 1951 | summary | ACCEPT (extracted) | Bound participated existence by one principal giver on an explicit adequacy premise |
| 1952 | summary | ACCEPT (extracted) | Test adequacy, total giving, borrower-only supply and strict ascent at esse |
| 1954 | summary | ACCEPT (extracted) | Test what self-understanding establishes about the giver and recipient of esse |
| 1959 | summary | ACCEPT (extracted) | Trace the necessary-being argument and test personal origins from self-knowledge and love |
| 1961 | summary | ACCEPT (extracted) | Research source independence and truthful historical disclosure |
| 1963 | summary | ACCEPT (extracted) | Orphan graft map; refute the one-best-effect rival to WN and derive necessary roots (#1926) |
| 1965 | summary | ACCEPT (extracted) | Test first supply against infinite forwarding on the same causal series |
| 1966 | summary | ACCEPT (extracted) | Test which transfers support a first source and what that source explains |
| 1967 | summary | ACCEPT (extracted) | Derive a bounded regress result and test Cartesian and cosmological source arguments |
| 1968 | summary | REPAIR (extracted) | Test what an unexplained contingent foundation leaves unexplained |
| 1970 | summary | ACCEPT (extracted) | Test whether producing a knower accounts for the source’s own understanding |
| 1971 | summary | REPAIR (extracted) | Research rational authorship versus necessary good-directed production |
| 1972 | summary | ACCEPT (extracted) | Test when distinct causal paths identify one actual source |
| 1976 | summary | not stated | Test whether a necessary law requires this very foundational being |
| 1980 | summary | ACCEPT (extracted) | Connect represented denials and belief-specific reasons to the population premise |
| 1983 | summary | ACCEPT (extracted) | Specify personal-source semantics and test original moral jurisdiction |
| 1984 | summary | ACCEPT (extracted) | Test first-agent cognitive and moral grounding against intrinsic source perfection |
| 1986 | summary | ACCEPT (extracted) | Fix personal-source semantics and test constitutive cognition and original standing |
| 1997 | summary | ACCEPT (extracted) | Test common sources across the merger signals and two resonator modes |
| 1998 | summary | ACCEPT_QUALIFIED (extracted) | Test whether good-directed nature requires a prior standard |
| 2003 | summary | ACCEPT (extracted) | Compile research in Lean and compare complete God-existence arguments in synthesis |
| 2007 | summary | ACCEPT (extracted) | Test finite giver panels and derive unity and perfection along causal ancestry |
| 2008 | summary | ACCEPT (extracted) | Test when observations on supplier chains favor a shared setting |
| 2019 | summary | ACCEPT (extracted) | Derive rational exercise of universal esse giving |
| 2021 | summary | not stated | Derive recipient willing from one operative beneficiary plan |
| 2022 | summary | ACCEPT (extracted) | Add narrower premise routes for God-existence arguments |
| 2025 | summary | ACCEPT (extracted) | Test fixed PLG theories for consistency and strict dependence paths |
| 2029 | summary | not stated | Compare same-moment giving bridges for received esse |
| 2031 | summary | not stated | Derive divine will from same-bearer appraised inclination |
| 2040 | summary | not stated | Test the strict-ground premises on the same labelled dependence edge |
| 2041 | summary | not stated | Sweep open stage 1–2 premises for derivations and omission models |
| 2085 | summary | not stated | Connect non-Aristotelian source readings to Catholicism case premises |
| 2086 | summary | not stated | Connect scoped rivals and audit disconnected argument families |
| 2092 | summary | not stated | Test the strict PLG supply bridge on fixed existence-fact labels |
| 2093 | summary | not stated | Test effect individuation in the witness-preservation route |
| 2094 | summary | not stated | Test the productive bridge with calibrated SCM withdrawal |
| 2104 | summary | not stated | Audit earlier owner arguments and verify two scope controls |
| 2105 | summary | REPAIR (extracted) | Audit source insufficiency and historical observation laws |
| 2106 | summary | ACCEPT (extracted) | Connect actual fusion and mereology to the GOD_4 existence routes |
| 2110 | summary | ACCEPT (extracted) | Place stage-one rival diagnostics and record incompatibility dispositions |
| 2113 | summary | not stated | Connect causality hubs to concrete necessary existence |
| 2114 | summary | not stated | Place Causality controls for first-mover and divine attributes |
| 2117 | summary | not stated | Connect finite common ancestry to direct grounding under root composition |
| 2118 | summary | ACCEPT (extracted) | Place conditional mutual-support refutations and isolate grade asymmetry |
| 2144 | summary | not stated | Investigate quantitative propensity grounding at the necessary source |
| 2151 | summary | REPAIR (extracted) | Investigate grounding of objective probabilistic order |
| 2152 | summary | ACCEPT (extracted) | Apply actualist domain transfer to the contingency route |
| 2153 | summary | REPAIR (extracted) | Absence of a pure perfection at an unlimited root: trichotomy and compiled E∘L (#2145 lane 1) |
| 2154 | summary | ACCEPT (extracted) | Certify range versus selection, the three omission scopes, and the scope of 0050b6ed (#2145 Lane 2) |
| 2162 | summary | ACCEPT_QUALIFIED (extracted) | Pure perfection to intellect and constitutive admissibility (#2145 lane 1b) |
| 2163 | summary | ACCEPT (extracted) | Type content-fixed favouring and three readings of 'because of goodness' (#2145 Lane 2b) |
| 2172 | summary | ACCEPT (extracted) | Joint coherence: the favouring dilemma for an impersonal foundation (#2145 Lane 4) |
| 2174 | summary | ACCEPT (extracted) | Closure for a root's own determinations: E from essence-grounded modality and carriage (#2145 premise E) |
| 2175 | summary | ACCEPT (extracted) | Cognition criterion: individuation trilemma and the axiarchic rival (#2145 premise C) |
| 2177 | summary | ACCEPT (extracted) | Purity premises under one criterion: restriction, reception and tensed knowing (#2145 premise P) |
| 2178 | summary | REPAIR (extracted) | Reasons tests at the recognition bridge: counterfactual guidance and self-application against imitability exemplars (#2145 premise C, round 3) |
| 2179 | summary | REPAIR (extracted) | The relation-of-reason account and the mirror-world rule (#2145 lane M) |
| 2180 | summary | not stated | Do possibilities need a mind? Conceptualism and non-real plurality at a simple root (#2145 lane H1) |
| 2181 | summary | not stated | Natural versus rational appetite on the purity family: the formal object, not the mode (#2145 lane H3) |
| 2182 | summary | not stated | Does inquiry's PSR reach a root's absences? Scope map, EXPLAINED_ABSENCE senses and the XN route (#2145 lane H2) |
| 2184 | summary | ACCEPT (extracted) | Carriage from the unity of a simple root: LE relocates, a route around LE via in-root purity (#2145 lane U) |
| 2187 | summary | ACCEPT (extracted) | Investigate intrinsic and extrinsic grounds of imitability modes |
| 2191 | summary | REPAIR (extracted) | Repair the post-merge semantic challenge of the #2103 modules: equivalences proved, re-presentations labelled, two disambiguations |
| 2192 | summary | ACCEPT (extracted) | Distinguish constituency, operation unity and object plurality under one criterion |
| 2193 | summary | REPAIR (extracted) | Repair the semantic challenge of #1575/#1576: realization-law rival reclassified, SUPPLY_EDGE senses, circular support disclosed |
| 2194 | summary | ACCEPT (extracted) | Trolley cases as tests of moral principles, and the senses of wholly good in Rowe's argument |
| 2198 | summary | ACCEPT (extracted) | Euthyphro as a test of goodness accounts: invariance, divine command's price, and the identity reply |
| 2199 | summary | ACCEPT (extracted) | Experience machine as a test of desirability-insofar-as-perfect: experientialism at two levels, DESIRABLE senses |
| 2203 | summary | not stated | Free-will cases as tests of the will step: luck relocated, governed route, documented stop for DNP_inv |
| 2204 | summary | ACCEPT (extracted) | Chinese room: three physicalist accounts of understanding and what each needs against grade closure (0bdb0436) |
| 2206 | summary | ACCEPT (extracted) | Classical permission rule on Rowe's signature: when drawn good is a blocking cost |
| 2207 | summary | ACCEPT (extracted) | Vat robustness of the sensible-motion floor: perceptual and first-personal supports, typed change-to-motion bridge |
| 2211 | summary | ACCEPT (extracted) | #2202: grade order of immateriality is a substantive middle term; 5ae23956 stays unmarked |
| 2214 | summary | REPAIR (extracted) | frontier: registrations count in statement_statuses (#1822); scanner skips comment lines (#1829) |
| 2217 | summary | ACCEPT (extracted) | Greek audit #388 follow-up: KINESIS senses, typed V.1 and VII.2 repairs, dispositions (#1557) |
| 2219 | summary | ACCEPT (extracted) | #1558: comparison audit #390 dispositions, sense-split moral error, typed Hume cause |
| 2227 | summary | REPAIR (extracted) | Repair legacy stage 1–2 sense mixings; retire MAXIMAL_1 as a duplicate (#2222) |
| 2228 | summary | REPAIR (extracted) | Re-route the esse family of 'more such' (d5a94eb1) onto 'more in being' (cffad050): 33 siblings |
| 2234 | summary | REPAIR (extracted) | #2103 slice 1: proof-coverage table, adapter and relay registrations |
| 2247 | summary | ACCEPT (extracted) | frontier-diff: report rule (d) closures resting on open premises as relabeling (#1842) |
| 2249 | summary | REJECTED (extracted) | Investigate noncognitive semantic grounding without simplicity |
| 2250 | summary | ACCEPT (extracted) | Research actualization coverage and differentiated explanatory grounds |
| 2251 | summary | ACCEPT (extracted) | #2218: robust truth-aptness as TRUTH_APT_4, with a checked bridge to aptitude |
| 2256 | summary | ACCEPT (extracted) | Retire seven carrier senses as not_a_meaning and guard carrier retirements (#2242 slice 1) |
| 2257 | summary | ACCEPT (extracted) | Re-route batch 3: esse-instance (cffad050) siblings for the four d5a94eb1 consumers #2243 unblocked |
| 2258 | summary | REPAIR (extracted) | Investigate source-supplied inference and intellectual perfection |
| 2259 | summary | REPAIR (extracted) | Classify cffad050 over IdentityCauseAscent: 24 reasons (+4 after #2257), two re-routes (new sibling for dd09ba2e) |
| 2260 | summary | ACCEPT (extracted) | Tag the binders of the CAUSE, SERIES_OF_CAUSES, SUPPOSITUM and GOD bridges (#2239) |
| 2261 | summary | ACCEPT (extracted) | research: realize function history and test source-level coverage |
| 2267 | summary | REPAIR (extracted) | Repair fake and vacuous sense bridges found by the bridge lint (#2262) |
| 2272 | summary | ACCEPT (extracted) | Maximal truth from actuality and a one-way being-to-truth comparison (#1840) |
| 2276 | summary | REPAIR (extracted) | Merge train 2026-11-29m: #2145 investigations (#2249, #2258, #2250), one-way truth–being bridge (#2272), generator fixes (#2270), cffad050 reasons (#2273) |
| 2285 | summary | REPAIR (extracted) | Dyadic conditional obligation: core laws, Chisholm and exception controls, retained-duty case (#2060) |
| 2288 | summary | ACCEPT (extracted) | Test restricted bruteness against the existential PSR |
| 2289 | summary | REPAIR (extracted) | Justification logic core and F6 evidence boundary (#2054) |
| 2294 | summary | ACCEPT (extracted) | Model theory for the well-founded support premise: independence, compactness, bounded depth (#2056) |
| 2299 | summary | REPAIR (extracted) | Investigate self-apprehension and the reception premise |
| 2300 | summary | ACCEPT (extracted) | Resolve B2 grounding actuality and test independent reason warrant |
| 2301 | summary | REPAIR (extracted) | research: investigate apprehension, intentionality and emergence |
| 2303 | summary | ACCEPT (extracted) | research: assess interactivist constitution of apprehension |
| 2304 | summary | REPAIR (extracted) | Trace existential-support compactness to the necessary-foundation routes |
| 2305 | summary | ACCEPT (extracted) | Test complete productive supply for one dependent |
| 2310 | summary | REPAIR (extracted) | argument_batch records: add spec-listed disambiguations to existing arguments (#2308) |
| 2311 | summary | REPAIR (extracted) | Merge train Q: #2288 #2300 #2303 |
| 2312 | summary | REPAIR (extracted) | Merge train R: #2301 #2304 #2305 #2310 |
| 2313 | summary | REPAIR (extracted) | Restate the thinker-local Cogito vocabulary over ThinkerGroundAncestor (#2296) |
| 2317 | summary | REPAIR (extracted) | Test whether a constituted whole supplies its own actuality (#1724) |
| 2320 | summary | ACCEPT (extracted) | Frame box: move FrameNecessaryAt to FrameBoxCore, state Holds' box and GoedelGod.Box through it (#2277 slice A) |
| 2322 | summary | ACCEPT (extracted) | Weight-free Pareto dominance of accounts and acceptance policies (#2315 slice 1) |
| 2327 | summary | REPAIR (extracted) | Merge train U: #2317 #2325 #2326 |
| 2330 | summary | REPAIR (extracted) | Existential non-borrowing and complete strict grounds at a necessary self-edge (#2316) |
| 2331 | summary | ACCEPT (extracted) | Foundation dominance under three declared stopping rules (#2315 slice 2) |
| 2333 | summary | REPAIR (extracted) | Register Frame.Communicates as a reception sense; tag Received and Critic.TruthApt (#2253) |
| 2334 | summary | not stated | Settle the concurrent-giving controls' cause and presence senses (#2037) |
| 2338 | summary | REPAIR (extracted) | Merge train W: #2330 #2333 #2334 #2339 |
| 2340 | summary | REPAIR (extracted) | Frame-box residue of the NECESSARY_11 retirement: link or classify (#2277 slice B, part 1) |
| 2341 | summary | REPAIR (extracted) | Frame-box residue: link the 33 Box-stated statements to NECESSARY_17 (#2277 slice B, part 2) |
| 2345 | summary | REPAIR (extracted) | Merge train X: #2340 #2341 (#2277 slice B) |
| 2347 | summary | ACCEPT (extracted) | Supersede verified arguments; recompose 15374d2f with a derived NECESSARY_17→NECESSARY_2 bridge (#2342) |
| 2349 | summary | ACCEPT (extracted) | Act/potency parameter-tag pilot for truth discover joins (#2344 step 2) |
| 2351 | summary | ACCEPT (extracted) | Merge train Y: #2346 #2347 #2349 |
| 2359 | summary | ACCEPT (extracted) | Read the potency rivals and their negations in POTENCY_2; Theta.6 as the bridge (#2350, part 1) |
| 2362 | summary | not stated | Count a linked sense as used only when Lean shows the statement reaches it (#2352) |
| 2367 | summary | ACCEPT (extracted) | Train 2026-12-04a: used-sense rule (#2362) and POTENCY_2 rival readings (#2359) |
| 2368 | summary | not stated | GOD cluster (#2239): supersede the maxime ens routes by GOD_4 -> GOD_2 bridged compositions |
| 2369 | summary | ACCEPT (extracted) | Train 2026-12-04b: POTENCY class 3 (#2361) |
| 2373 | summary | not stated | Derive ClassicalGodIsSummaGod (GOD_4 -> GOD_2) from a GOD_2 naming premise and root-route IsGod statements |
| 2378 | summary | ACCEPT (extracted) | Neutral-parameter markers for the used-sense rule (#2352) |
| 2381 | summary | ACCEPT (extracted) | Train 2026-12-04c: sense hygiene (#2365, #2354, #2377, #2378) and GOD cluster (#2368, #2373) |
| 2387 | summary | ACCEPT (extracted) | Derive the borrowing premise from matched exercise grounds |
| 2390 | summary | ACCEPT (extracted) | Test assent on a fixed represented existence assertion |
| 2393 | summary | ACCEPT (extracted) | Assess intrinsic essence as a reason for a necessary bearer’s existence |
| 2394 | summary | ACCEPT (extracted) | Test an intrinsic stopping rule on a fixed necessary foundation |
| 2396 | summary | ACCEPT (extracted) | Derive mirror power covariance from transport of a guaranteeing choice |
| 2399 | full | ACCEPT_QUALIFIED (re-check of 2978909c3) | Narrow the contingent-existence PSR route and test its brute-foundation rival |
| 2400 | full | ACCEPT_QUALIFIED (re-check of 33e6045b4) | Actuality import vs calibrated causal coverage: compiled residual lemmas and controls |
| 2401 | summary | not stated | docs: single-source binding agent policies (closes #2335) |
| 2405 | summary | REPAIR (extracted) | POTENCY link triage remainder (#2350): other-named potency binders, 175a2cc4 over-link, c6d6379b, P3 re-points, BEING_1 carrier |
| 2407 | summary | ACCEPT (extracted) | NECESSARY frame-box follow-ups: BoxExistsAt states NECESSARY_2; schema relations registered (#2277, #2343) |
| 2409 | summary | ACCEPT (extracted) | Integrate policy consolidation, Comparator binder fix, POTENCY and frame-box curation |
| 2413 | summary | ACCEPT (extracted) | Classify the 29 unclear Type-valued carrier senses (#2323) |
| 2418 | full | ACCEPT_QUALIFIED (re-check of 47b077414) | truth definitional-refutations: worklist of rivals refuted by definition; triage and CONCRETE_6 unlink of two Platonist rivals |
| 2419 | full | REPAIR (re-check of f9fefce6e: P1-3 inertia/inertial link 90cb2e36) | Lexicon: technical entries for load-bearing untraced terms, with equivocation findings (#1652) |
| 2420 | summary | ACCEPT_QUALIFIED (extracted) | Integrate neutral-marker bindings, carrier-sense classification and load-bearing lexicon terms |
| 2421 | full | ACCEPT (re-check of 4137f7c83) | Relate the eminent, virtual, pure and subsistent senses; repair the timeless gloss |
| 2422 | full | REPAIR (re-check of 75222360b: P2-A, P2-B); ACCEPT at fd76252eb | Equivocation repair: apprehension, reception, determination, noesis, impersonal source (#2419 findings 1, 3, 10, 11, 13) |
| 2423 | full | ACCEPT (re-check of 1f4074fff, the merged head) | Relate the giver, creator, uncaused and inertia senses (equivocation findings 6, 8, 12, 14) |
| 2425 | summary | not stated | No new debt; scout's rule: contract, advisory scout report and lexicon entry review in the gate |
| 2427 | full | ACCEPT (re-check of 7c1cabb02); ACCEPT_QUALIFIED at 55bd2493e | Definitional-refutations audit, second pass: countermodels recorded as objections now test; classical refutations scoped |
| 2428 | full | REPAIR (delta review of f60115671) | Unbundle the Ontic profile and PSR arena into sense-level definitions for exist, actual, cause and true |
| 2430 | full | ACCEPT_QUALIFIED (re-check of e312ad0a4; was ACCEPT_AFTER_REPAIR at 4e86e3a67) | Rivals to non-contradiction and excluded middle stated in NEGATION_2, with controls |
| 2431 | full | ACCEPT AFTER ONE REPAIR (re-check of 187bd691e): R1 and R2 done as stated; new P2 RC1, 8 failing fields dropped from corpus/lexicon-allowlist.json, contrary to the 3cf1eedf note and the PR body | Retire the bundled Ontic senses, rebind purity reception, and backfill GIVER_OF_BEING and contingency links on root paths |
| 2450 | full | ACCEPT (delta) | Test whether explaining contingent existence requires a concrete producer |
| 2452 | full | ACCEPT (qualified, delta at 09686c9ea) | Test when an exercise depends on its bearer’s existence |
| 2453 | full | ACCEPT (re-check and delta) | A comparative reason to believe in a necessary foundation under a declared standard |
| 2454 | full | ACCEPT (re-check and consolidation review) | From the producer premises to a necessary actual root and GOD_4 |
| 2455 | full | ACCEPT (consolidation recheck at 6c8b45729) | Compare explanatory ancestry with selection of whole populations by value |
| 2457 | full | ACCEPT WITH QUALIFICATIONS (re-check) | Test whether a first source can be part of its effects (#143) |
| 2458 | full | ACCEPT WITH QUALIFICATIONS (re-check) | Test whether a gapless whole can include the first source (#143) |
| 2460 | full | ACCEPT WITH QUALIFICATIONS (re-check) | When does excluding denial give reason to believe GOD_4 exists? (#143) |
| 2461 | full | ACCEPT WITH QUALIFICATIONS (re-check), ACCEPT (final delta) | Does the source of a teacher's existence contribute to the pupil's skill? (#143) |
| 2464 | summary | both pilots CORRECTED (challenge); meaning repairs and Lean module NOT CHALLENGED | Make the method of investigation binding, check it in Lean, and land the foundation-comparison branch |
| 2465 | full | CORRECT BEFORE MERGE (challenge); CORRECT TWO WORDINGS BEFORE MERGE (re-check of 873301dc5); the wording corrections are NOT RE-CHECKED | Repair the basic terms, compute their state from Lean, and write the five self-undermining tests |
| 2466 | full | CORRECT BEFORE MERGE (challenge of the first draft); ACCEPT WITH P2 CORRECTIONS (re-check of f4c268cac); the corrections in f45a6a7bd are NOT RE-CHECKED | Add the floor vocabulary in Lean and the rule for translating rivals |
| 2468 | full | CORRECT BEFORE MERGE (challenge of fb6e99a22); CORRECT BEFORE MERGE (re-check of 34d1d0926: one P1, a wrong count, and ten P2); the corrections made after the re-check are NOT RE-CHECKED | Record the floor vocabulary in the corpus and register its theorems as results |
| 2470 | full | CORRECT BEFORE MERGE (challenge of 138f0e5fc: three P1); CORRECT BEFORE MERGE (re-check of 2c378497a: two P1); the corrections made after the re-check are NOT RE-CHECKED | Move the question about epistemic reasons in the thin sense to the floor vocabulary |
| 2471 | full | CORRECT BEFORE MERGE (challenge of c68cfd968: eight P1); CORRECT BEFORE MERGE (re-check of 9bf3cd791: two P1, both of wording); the corrections made after the re-check are NOT RE-CHECKED | A calibration set for the method |
| 2473 | full | CORRECT BEFORE MERGE (challenge of 848368c94: three P1); CORRECT BEFORE MERGE (re-check of 56b5b587c: two P1, both of wording); the corrections made after the re-check are NOT RE-CHECKED | A failure without bridges makes the verdict hold without the bridges of earlier failures |
| 2482 | full | CORRECT BEFORE MERGE (challenge of 003848baa: two P1, both of wording or definition; no Lean change needed); the repairs in Part 2 are NOT RE-CHECKED | One-way intelligibility halves weaken the route to the one-way being/truth comparison (#1840) |
| 2485 | full | CORRECT BEFORE MERGE (challenge of d98460b8c: one P1, of wording; repaired by adding the converse lemma and scoping the claims; no change to the existing theorems' statements); the repairs in Part 2 are NOT RE-CHECKED | Moral accuracy and general reliability: domain-weighted ceiling, threshold and probability bounds (#1587) |
| 2488 | full | CORRECT BEFORE MERGE (challenge of b4842dc5: one P1, of wording only: the invariant's coverage is overstated in docs/corpus-model.md and the PR body; all four core records are sound and bound exactly; no Lean statement is affected); the repairs in Part 2 are NOT RE-CHECKED | Territory: checked inconsistent-core records for bundle eliminations (#548) |
| 2490 | full | CORRECT BEFORE MERGE (challenge of da70687e: one P1, of wording about what the consumers of fad8af3e give; no Lean change needed); the repairs in Part 2 are NOT RE-CHECKED | Third Way route: the NECESSARY_PER_SE_2 being is maximal in being (#372) |
| 2491 | full | CORRECT BEFORE MERGE (challenge of f57e816c: one P1, wording of what A2 plus present activity gives; no Lean change required, two optional one-conjunct additions offered for P2-1 and P2-5); the repairs in Part 2 are NOT RE-CHECKED | Empty moment versus empty history: scope of inert emptiness (#436) |
| 2492 | full | ACCEPT (re-check of e78dd74a; the challenge of c3ff903f was CORRECT BEFORE MERGE with four P1s, all resolved) | Collin's reverse ontological argument: source, formal step, strict-requirement mirror and parity reply (#437) |
| 2494 | full | CORRECT BEFORE MERGE (challenge of 6b5b526b: one P1, the claim that the shared world-level facts "settle none of the four profiles", which no control backs for `CoPresent` and which the corpus's own `CoherentAtNow` bridge contradicts; repairable by wording or by one general conjunct; no Lean bug); the repairs in Part 2 are NOT RE-CHECKED | Ex nihilo giving, production out of a subject, conservation and co-presence (#462, Model 4) |
| 2495 | full | ACCEPT (re-check of b7425e41; the challenge of d18d2bbb was CORRECT BEFORE MERGE with two P1s, both resolved) | Pointed and unpointed Kripke models: designated actuality controls (#467) |
| 2496 | full | CORRECT BEFORE MERGE (re-check of 1af917da: repairs of P1-1, P1-2, P2-1 to P2-3 and P3-1 to P3-4 hold; new P1-3, an unbacked reuse claim in the attempt summary, and P3-6 repaired afterwards and NOT RE-CHECKED) | Finite character of admissible profiles and the empty profile (#484, targets 2 and 3) |
| 2497 | full | ACCEPT_QUALIFIED (delta re-check of 0e74c81a, R-1 and R-2 applied, R-3 deferred, not re-checked); challenge of 6c08de2b was CORRECT BEFORE MERGE (Lean proofs and both neutral markers accepted; four P1 prose and record overclaims: the "single premise" claim, an asymmetric rival burden, the unresolved sense of the law, a misattributed `tests` diagnosis); the repairs in Part 2 are NOT RE-CHECKED | Matched local, law and concrete makers; adapter to NecessaryConcreteAt (#485) |
| 2504 | full | CORRECT BEFORE MERGE (re-check of e64c846c3: all fifteen findings of the first round resolved, one new P1 of one line in the added text); first round CORRECT BEFORE MERGE (challenge of 42b96abcf: four P1) | Keep research findings that stood only in five issues |
<!-- END GENERATED -->
