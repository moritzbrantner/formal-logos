module

public import TruthCore.Causality.TermSenseForks2
public import TruthCore.Causality.AxiarchicFoundation
public import TruthCore.Causality.MoreSuchSenseCollapse
public import TruthCore.Alternatives.PhysicalGround
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question75.Subsistence
public import TruthCore.Causality.DependenceToActOfBeing

/-! # How the senses of eminent, virtual, pure and subsistent relate

Equivocation repair for the divine-perfection and containment family (PR #2419
findings 4, 5, 7 and 9). Analyst formulations, attribution deferred. Each
section declares a sense that had no Lean declaration, or states in Lean how two
existing senses of one word relate. The disambiguation records that cite these
declarations say which use takes which sense and why no argument passes between
them. Nothing here is a premise of a registered argument, and no model is a
metaphysical possibility: each witnesses only its stated formal interpretation.

* **Eminent.** Descartes's eminent containment (Second Replies, Definition IV, as
  DEF 705f28fe paraphrases it: what is present differs in quality but suffices
  to take the perfection's place) is declared from a formal-possession relation and
  an explicitly primitive place-supplying relation. Aquinas's virtual act
  (IN_ACT_2, `ActFrame.InActVirtually`, a power to produce) is a primitive with
  no definitional link to it: the two are independent in the models below, so a
  route that reads one premise in each needs a bridge. The eminent comparative
  (MORE_4) contains virtual act as a conjunct, so it strengthens IN_ACT_2.
* **Virtual.** CONTAINED_IN_3 (`ContainsVirtually`) is containment without
  apprehension. Filled with q.4 a.2 virtual act as its containment relation, it
  holds exactly when the cause has the perfection virtually and does not
  apprehend it. So virtual act by an apprehending cause is not CONTAINED_IN_3,
  and CONTAINED_IN_3 with another containment relation need not be virtual act:
  neither sense includes the other.
* **Pure.** PURE_1, the pure perfection `Pure d` of DEF-PURE-PERFECTION, is
  declared as the field of a one-field frame, as IN_ACT_4 is the field of
  `GradesFrame`. The respect independently pure of a candidate
  (`PhysicalGround.IndependentlyPure`) depends on which simple beings a table
  has: across the physical-ground tables it agrees with no fixed classification
  of respects, so it is not a reading of a content classification such as
  `Pure`.
* **Subsistent.** Subsistence of a form in the sense of q.75 a.2 (non-inherence,
  or that with completeness in a species) does not give its own being in the
  real-identity sense (OWN_BEING_2): one model has both subsistence senses and
  esse really other than essence.
-/

@[expose] public section

namespace TruthCore.Causality.PerfectionSenseRelations

open TruthCore.Causality.TermSenseForks (ActFrame)
open TruthCore.Causality.AxiarchicFoundation (ContainsVirtually)
open TruthCore.Causality.MoreSuchSenseCollapse (EminentComparative)
open TruthCore.Alternatives.PhysicalGround (Table IndependentlyPure table Node Perf)
open TruthCore.Latin.Aquinas.SummaTheologiae.HumanIntellect
  (OperationAttribution SubsistsInWeakSense SubsistsAsComplete)
open TruthCore.Causality.DependenceToActOfBeing (EsseReallyIsEssence)

/-! ## Eminent -/

/-- EMINENT_2: Descartes's eminent containment (Second Replies, Definition IV;
DEF 705f28fe gives the source text). `x` contains the perfection `r` eminently
when `x` does not have `r` formally (what is present differs in quality) but has
formally some `q` that suffices to take the place of `r` (`SuppliesPlaceOf q r`).
Analyst formalization of the paraphrase in DEF 705f28fe; the source wording is
not re-read here (attribution deferred). `Formal` is a parameter for formal
possession; `SuppliesPlaceOf` is explicitly primitive. Neither is identified with
Aquinas's formal or virtual act. -/
def CartesianEminentlyContains {B R : Type} (Formal : B → R → Prop)
    (SuppliesPlaceOf : R → R → Prop) (x : B) (r : R) : Prop :=
  ¬ Formal x r ∧ ∃ q, Formal x q ∧ SuppliesPlaceOf q r

/-- Descartes's "formally or eminently" (Second Replies, Definition IV and Axiom
V; DEF 705f28fe). -/
def CartesianFormallyOrEminentlyContains {B R : Type} (Formal : B → R → Prop)
    (SuppliesPlaceOf : R → R → Prop) (x : B) (r : R) : Prop :=
  Formal x r ∨ CartesianEminentlyContains Formal SuppliesPlaceOf x r

/-- Cartesian eminent and formal containment of one perfection exclude each
other by the definition. -/
theorem cartesianEminent_not_formal {B R : Type} {Formal : B → R → Prop}
    {SuppliesPlaceOf : R → R → Prop} {x : B} {r : R}
    (h : CartesianEminentlyContains Formal SuppliesPlaceOf x r) : ¬ Formal x r :=
  h.1

/-- EMINENT_3 strengthens EMINENT_1: the eminent comparative has its perfection
virtually (IN_ACT_2). -/
theorem eminentComparative_inActVirtually {B R : Type} {A : ActFrame B R}
    {Surpasses : R → B → B → Prop} {r : R} {x y : B}
    (h : EminentComparative A Surpasses r x y) : A.InActVirtually x r :=
  h.1

/-- The converse fails: virtual act without surpassing is no eminent
comparative. -/
theorem inActVirtually_not_eminentComparative :
    ∃ (A : ActFrame Unit Unit) (Surpasses : Unit → Unit → Unit → Prop),
      A.InActVirtually () () ∧ ¬ EminentComparative A Surpasses () () () :=
  ⟨⟨fun _ _ => False, fun _ _ => True, fun _ _ => False, fun _ _ => False,
      fun _ _ _ => False⟩, fun _ _ _ => False, trivial, fun h => h.2⟩

/-- An act frame over one being and two respects, with formal act exactly at
`false` and virtual act as given. -/
def twoRespectFrame (virtual : Bool → Prop) : ActFrame Unit Bool :=
  ⟨fun _ r => r = false, fun _ r => virtual r, fun _ _ => False, fun _ _ => False,
    fun _ _ _ => False⟩

/-- Cartesian eminence and Thomist virtual act are independent, even when
Cartesian formal possession is read as the frame's own formal act: one model has
Cartesian eminence of `true` without virtual act, the other virtual act of `true`
without Cartesian eminence. No definition settles their relation; a bridge
between them is an open premise. Encoding artifacts: the first model has no
virtual act at all, and the second no formal act, so nothing is supplied. -/
theorem cartesianEminence_virtualAct_independent :
    (∃ (A : ActFrame Unit Bool) (SuppliesPlaceOf : Bool → Bool → Prop),
      CartesianEminentlyContains A.InActFormally SuppliesPlaceOf () true ∧
        ¬ A.InActVirtually () true) ∧
    (∃ (A : ActFrame Unit Bool) (SuppliesPlaceOf : Bool → Bool → Prop),
      A.InActVirtually () true ∧
        ¬ CartesianEminentlyContains A.InActFormally SuppliesPlaceOf () true) := by
  refine ⟨⟨twoRespectFrame (fun _ => False), fun q r => q = false ∧ r = true, ?_, ?_⟩,
    ⟨twoRespectFrame (fun _ => True), fun _ _ => False, ?_, ?_⟩⟩
  · exact ⟨by simp [twoRespectFrame], false, rfl, rfl, rfl⟩
  · simp [twoRespectFrame]
  · simp [twoRespectFrame]
  · rintro ⟨_, _, _, h⟩
    exact h

/-! ## Virtual -/

/-- CONTAINED_IN_3 with a virtual-act relation in its containment slot is that
relation without apprehension. Stated for any relation `Virtual`, so it covers
both `ActFrame.InActVirtually` (IN_ACT_2) and the q.4 a.2 row
`PhysicalGround.Table.Virtual`. -/
theorem containsVirtually_virtualAct_iff {B R : Type} (Virtual Apprehends : B → R → Prop)
    (b : B) (r : R) :
    ContainsVirtually Virtual Apprehends b r ↔ Virtual b r ∧ ¬ Apprehends b r :=
  Iff.rfl

/-- A cause that has a perfection virtually and apprehends it does not contain it
in the CONTAINED_IN_3 sense. -/
theorem apprehendingVirtualCause_not_containsVirtually {B R : Type}
    {Virtual Apprehends : B → R → Prop} {b : B} {r : R}
    (hApprehends : Apprehends b r) :
    ¬ ContainsVirtually Virtual Apprehends b r :=
  fun h => h.2 hApprehends

/-- With virtual act in its containment slot, CONTAINED_IN_3 is included in
virtual act. The inclusion is strict by
`apprehendingVirtualCause_not_containsVirtually`. -/
theorem containsVirtually_virtualAct_sub {B R : Type} {Virtual Apprehends : B → R → Prop}
    {b : B} {r : R} (h : ContainsVirtually Virtual Apprehends b r) : Virtual b r :=
  h.1

/-- The two non-inclusions, each in its own model. Virtual act of an apprehending
cause is not CONTAINED_IN_3 when virtual act fills the containment slot. With a
containment relation other than virtual act, CONTAINED_IN_3 holds without
virtual act. The second conjunct changes the containment relation: on the q.4 a.2
instantiation CONTAINED_IN_3 is strictly inside virtual act
(`containsVirtually_virtualAct_sub`). Encoding artifacts: one being and one
respect; in the second model virtual act is empty and containment is total. -/
theorem virtualAct_containedIn3_noninclusions :
    (∃ (A : ActFrame Unit Unit) (Apprehends : Unit → Unit → Prop),
      A.InActVirtually () () ∧ ¬ ContainsVirtually A.InActVirtually Apprehends () ()) ∧
    (∃ (A : ActFrame Unit Unit) (Contains Apprehends : Unit → Unit → Prop),
      ContainsVirtually Contains Apprehends () () ∧ ¬ A.InActVirtually () ()) := by
  refine ⟨⟨⟨fun _ _ => False, fun _ _ => True, fun _ _ => False, fun _ _ => False,
      fun _ _ _ => False⟩, fun _ _ => True, trivial,
      apprehendingVirtualCause_not_containsVirtually trivial⟩,
    ⟨⟨fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False,
      fun _ _ _ => False⟩, fun _ _ => True, fun _ _ => False, ⟨trivial, id⟩, id⟩⟩

/-! ## Pure -/

/-- The frame of PURE_1 (DEF-PURE-PERFECTION): one explicitly primitive field.
`Pure d` says that the determination `d` is an actuality that involves no
potency, limitation or reception. Lean fixes only its type; each interpretation
supplies which determinations are pure. -/
structure PurityFrame (D : Type) where
  /-- PURE_1: `d` is a pure perfection. -/
  Pure : D → Prop

/-- In the table with a simple body, the bodily respect is independently pure of
the formally mental ground. -/
theorem bodily_independentlyPure_with_simpleBody :
    IndependentlyPure (table true false false true) Node.ground Perf.bodily :=
  ⟨Node.simpleBody, by decide, by simp [table], by simp [table]⟩

/-- In the same table without the simple body, it is not. -/
theorem bodily_not_independentlyPure_without_simpleBody :
    ¬ IndependentlyPure (table true false false false) Node.ground Perf.bodily := by
  rintro ⟨x, hx, hc, hf⟩
  cases x <;> simp_all [table]

/-- `IndependentlyPure` is no classification of respects by their content: no
`Pure` on the respects agrees with it for the formally mental ground across the
physical-ground tables, since only the presence of a simple body changes its
verdict on the bodily respect. -/
theorem independentlyPure_not_a_content_classification :
    ¬ ∃ Pure : Perf → Prop, ∀ (a b : Bool) (r : Perf),
      IndependentlyPure (table true false a b) Node.ground r ↔ Pure r := by
  rintro ⟨Pure, h⟩
  exact bodily_not_independentlyPure_without_simpleBody
    ((h false false Perf.bodily).2 ((h false true Perf.bodily).1
      bodily_independentlyPure_with_simpleBody))

/-! ## Subsistent -/

/-- A principle can subsist in both q.75 senses (non-inherence, and that with
completeness in a species) while its esse is really other than its essence
(not OWN_BEING_2). The q.75 senses do not give subsistent esse; ST I q.7 a.2
says a subsistent created form has received esse. -/
theorem subsistentForm_not_thereby_ownBeing :
    ∃ (a : OperationAttribution Bool Unit) (esseOf essenceOf : Bool → Bool),
      SubsistsInWeakSense a true ∧ SubsistsAsComplete a true ∧
        ¬ EsseReallyIsEssence esseOf essenceOf true := by
  refine ⟨⟨fun _ _ => False, fun _ => False, fun _ => False, fun _ => True⟩,
    fun _ => false, id, ?_, ?_, ?_⟩
  · exact id
  · exact ⟨id, trivial⟩
  · simp [EsseReallyIsEssence]

end TruthCore.Causality.PerfectionSenseRelations
