module

public import Mathlib.Computability.DFA
public import TruthCore.Causality.Round4Revisited
public import TruthCore.Logic.StrengthComparison

/-!
The Chinese room as a test of three physicalist accounts of what fixes
understanding, and of what each account needs to deny that intellect follows
the grade of immateriality (`STMT-INTELLECT-FOLLOWS-GRADE-OF-IMMATERIALITY`,
`IntellectFollowsGradeOfImmateriality`).

Analyst formulations, attribution deferred (owner direction 2026-11-05). The
labels "computational functionalism", "biological naturalism" and
"teleosemantic consumer-function physicalism" name the positions defined by the
types below; no author is attributed these universals. Searle, Cole, Millikan
and Papineau are navigation leads only. See `docs/notes/chinese-room.md`.

Vocabulary.
* `Program α`: a formal transition structure over the symbol alphabet `α`,
  given by Mathlib's `DFA` on a state type of its own. A program that answers
  questions is represented by the recognizer of the transcripts it treats as
  correct question/answer exchanges (the standard encoding of a transducer as
  a recognizer of input/output pairs); Mathlib has no Mealy machine, and the
  encoding keeps the transition structure, which is what the room fixes.
* `SameProgram` (SAME_FORMAL_STRUCTURE_1): the two state-transition structures
  are isomorphic (`DFA.reindex` by an equivalence of states).
* `SameBehaviour` (SAME_FORMAL_STRUCTURE_2): the two programs accept the same
  language. `sameProgram_sameBehaviour` proves the first implies the second;
  `behaviour_not_program` shows the converse fails.
* `Frame`: bearers with their whole-bearer program, their intrinsic
  causal-power profile, their etiological consumer-function profile, a
  realization relation and actual understanding of a content.

No declaration here says that anything understands, is material, or lacks a
program. Every model below is a finite formal interpretation, not a claim about
metaphysical possibility.
-/

@[expose] public section

namespace TruthCore.Alternatives.ChineseRoom

open TruthCore.Causality.Round4Revisited
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic.StrengthComparison

/-! ## Formal transition structure -/

section Programs

/-- A formal transition structure over the symbol alphabet `α`: a state type
and a deterministic automaton on it (Mathlib's `DFA`: a start state, a
transition function and a set of accepting states). It records what a rulebook
fixes: which state follows which on which symbol, and which transcripts count
as correct. It records nothing about the stuff that implements it, its causal
powers or its history. -/
structure Program (α : Type) where
  State : Type
  dfa : DFA α State

variable {α : Type}

/-- SAME_FORMAL_STRUCTURE_1, same program: the two transition structures are
isomorphic, by an equivalence of states carrying start, transitions and
accepting states of the one onto the other. This is the sense in which the man
who has memorized the rulebook runs the very program the speaker's Chinese
processing realizes. -/
def SameProgram (P Q : Program α) : Prop :=
  ∃ g : P.State ≃ Q.State, DFA.reindex g P.dfa = Q.dfa

/-- SAME_FORMAL_STRUCTURE_2, same behaviour: the two programs accept exactly the
same transcripts, whatever their internal states (the Turing-test sense). -/
def SameBehaviour (P Q : Program α) : Prop :=
  P.dfa.accepts = Q.dfa.accepts

/-- Same program implies same behaviour (Mathlib's `DFA.accepts_reindex`). -/
theorem sameProgram_sameBehaviour {P Q : Program α} (h : SameProgram P Q) :
    SameBehaviour P Q := by
  obtain ⟨g, hg⟩ := h
  unfold SameBehaviour
  rw [← hg, DFA.accepts_reindex]

theorem sameProgram_refl (P : Program α) : SameProgram P P :=
  ⟨Equiv.refl _, rfl⟩

/-- A program that never changes state: every transition returns to the state it
started from. `Static` constrains every state, reachable or not: a bearer whose
executions never change state realizes a program whose *reachable* transitions are
fixed, which is `Static` only after trimming unreachable states. So "no change of
state" gives `Static` only under a reachability assumption, an OPEN qualification of
the immutability-to-static bridge. -/
def Static (P : Program α) : Prop :=
  ∀ s a, P.dfa.step s a = s

end Programs

/-! ## Bearers -/

/-- A frame of bearers (systems, persons, rooms, anything that might
understand), with:

* `org x`: the program `x` realizes on the symbol interface, as a whole bearer
  (for the man in the room this includes his English competence, not only the
  memorized rulebook);
* `power x`: `x`'s intrinsic causal-power profile in processing the symbols
  (for a brain, the kind of neural process engaged), a primitive;
* `func x`: `x`'s etiological consumer-function profile, the functions its
  symbol-processing states have from selection or learning history, a
  primitive;
* `realizedIn s x`: `s` is wholly realized by the activity of `x` (the system
  the man runs by following the rulebook in his head), a primitive with no
  structural law assumed;
* `Understands x q`: `x` actually understands the content `q` (DEF-UNDERSTANDS,
  UNDERSTANDING_1), not merely produces the right symbols.

No relation between the fields is assumed. -/
structure Frame (B α Q K E : Type) where
  org : B → Program α
  power : B → K
  func : B → E
  realizedIn : B → B → Prop
  Understands : B → Q → Prop

variable {B α Q K E : Type}

/-- UNDERSTANDING_1: intrinsic understanding, the bearer itself grasps the
content `q` (original intentionality). The room verdict denies this of the man. -/
def UnderstandsIntrinsically (F : Frame B α Q K E) (x : B) (q : Q) : Prop :=
  F.Understands x q

/-- UNDERSTANDING_2: behavioural competence, `x` behaves on the symbol
interface exactly as some bearer that understands `q` (the Turing-test sense).
The man in the room has it by construction. -/
def BehavesAsUnderstander (F : Frame B α Q K E) (x : B) (q : Q) : Prop :=
  ∃ y, F.Understands y q ∧ SameBehaviour (F.org x) (F.org y)

/-- UNDERSTANDING_3: derived intentionality, some understander of `q` takes
`x`'s symbols to be about `q` (`Interprets a x q`). The symbols in
the room have it from the rulebook's authors and the Chinese questioners. -/
def DerivedIntentionality (F : Frame B α Q K E) (Interprets : B → B → Q → Prop)
    (x : B) (q : Q) : Prop :=
  ∃ a, F.Understands a q ∧ Interprets a x q

/-! ## Three accounts of what fixes understanding -/

/-- (a) Computational functionalism, supervenience half of its positive
mechanism: understanding is fixed by the program. Bearers realizing the same
program (SAME_FORMAL_STRUCTURE_1) understand the same contents. -/
def ProgramFixesUnderstanding (F : Frame B α Q K E) : Prop :=
  ∀ x y q, SameProgram (F.org x) (F.org y) →
    (UnderstandsIntrinsically F x q ↔ UnderstandsIntrinsically F y q)

/-- The behaviourist (Turing-test) variant: understanding is fixed by
input–output behaviour (SAME_FORMAL_STRUCTURE_2). Strictly stronger than
`ProgramFixesUnderstanding` (`behaviourFixes_programFixes`). -/
def BehaviourFixesUnderstanding (F : Frame B α Q K E) : Prop :=
  ∀ x y q, SameBehaviour (F.org x) (F.org y) →
    (UnderstandsIntrinsically F x q ↔ UnderstandsIntrinsically F y q)

theorem behaviourFixes_programFixes {F : Frame B α Q K E}
    (h : BehaviourFixesUnderstanding F) : ProgramFixesUnderstanding F :=
  fun x y q hp => h x y q (sameProgram_sameBehaviour hp)

/-- (b) Biological naturalism, supervenience half of its positive mechanism:
understanding is fixed by the bearer's intrinsic causal powers. Its standard
formulation also asserts the necessity conjunct of `CausalPowerExclusion`
(only what has brain-equivalent powers understands); that half is stated
there, not here. Bearers with the same causal-power profile
understand the same contents, whatever program they run. -/
def CausalPowersFixUnderstanding (F : Frame B α Q K E) : Prop :=
  ∀ x y q, F.power x = F.power y →
    (UnderstandsIntrinsically F x q ↔ UnderstandsIntrinsically F y q)

/-- (c) Teleosemantic consumer-function physicalism, supervenience half of its
positive mechanism: understanding is fixed by the etiological functions of the
bearer's symbol-processing states. Its constitutive formulation also asserts
the necessity conjunct of `EtiologicalExclusion` (no history, no content);
that half is stated there, not here. Bearers with the same consumer-function profile
understand the same contents; intrinsic duplicates with different histories
need not. -/
def ConsumerFunctionFixesUnderstanding (F : Frame B α Q K E) : Prop :=
  ∀ x y q, F.func x = F.func y →
    (UnderstandsIntrinsically F x q ↔ UnderstandsIntrinsically F y q)

/-! ## The room -/

/-- The room constraint: two bearers with the same program differ in
understanding. Exactly the negation of `ProgramFixesUnderstanding`
(`roomConstraint_iff`). -/
def RoomConstraint (F : Frame B α Q K E) : Prop :=
  ∃ x y q, SameProgram (F.org x) (F.org y) ∧
    UnderstandsIntrinsically F y q ∧ ¬ UnderstandsIntrinsically F x q

theorem roomConstraint_iff (F : Frame B α Q K E) :
    RoomConstraint F ↔ ¬ ProgramFixesUnderstanding F := by
  constructor
  · rintro ⟨x, y, q, hp, hy, hx⟩ hfix
    exact hx ((hfix x y q hp).2 hy)
  · intro h
    by_contra hno
    apply h
    intro x y q hp
    constructor
    · intro hx
      by_contra hy
      obtain ⟨g, hg⟩ := hp
      refine hno ⟨y, x, q, ⟨g.symm, ?_⟩, hx, hy⟩
      rw [← hg]
      simp [DFA.reindex]
    · intro hy
      by_contra hx
      exact hno ⟨x, y, q, hp, hy, hx⟩

/-- Case fact: the native speaker understands the content `q` (Chinese). -/
def SpeakerUnderstands (F : Frame B α Q K E) (speaker : B) (q : Q) : Prop :=
  UnderstandsIntrinsically F speaker q

/-- The room verdict (the first-person datum): the man following the rulebook
does not understand `q`. It concerns the man, not every system he runs. -/
def RoomVerdict (F : Frame B α Q K E) (man : B) (q : Q) : Prop :=
  ¬ UnderstandsIntrinsically F man q

/-- Bearer identification: the man himself, as a whole bearer, realizes the
speaker's program. The systems reply denies that the man is the bearer of the
speaker's program: he is one part of the system that runs it. -/
def BearerIdentification (F : Frame B α Q K E) (man speaker : B) : Prop :=
  SameProgram (F.org man) (F.org speaker)

/-- Internalization (Searle's reply to the systems reply): some bearer other
than the man and the speaker, wholly realized by his activity, realizes the
speaker's program (the man has memorized the rulebook and works in his head). -/
def Internalization (F : Frame B α Q K E) (man speaker : B) : Prop :=
  ∃ s, s ≠ man ∧ s ≠ speaker ∧ F.realizedIn s man ∧ SameProgram (F.org s) (F.org speaker)

/-- Inheritance: understanding passes from a wholly realized system to the
bearer that realizes it. -/
def UnderstandingInherits (F : Frame B α Q K E) : Prop :=
  ∀ s x q, F.realizedIn s x → UnderstandsIntrinsically F s q → UnderstandsIntrinsically F x q

/-- The systems reply's commitment in the internalized room: a bearer other
than the man, wholly realized by his activity, understands `q` while the man
does not. -/
def SystemsReplyPrice (F : Frame B α Q K E) (man : B) (q : Q) : Prop :=
  ∃ s, s ≠ man ∧ F.realizedIn s man ∧ UnderstandsIntrinsically F s q ∧
    ¬ UnderstandsIntrinsically F man q

/-! ## What each account needs to deny intellect to the altogether immaterial -/

/-- ALTOGETHER_IMMATERIAL_2 at a bearer: neither composed of matter and form
nor a component of anything. Exactly the antecedent of
`ImmaterialIsIntellectualReading`, named here so that the three exclusions
below can state it; no existing declaration names it alone. -/
def AltogetherImmaterial (ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop) (z : B) : Prop :=
  ¬ ComposedOfMatterAndForm z ∧ ∀ y, ¬ ComponentOf z y

/-- What (a) needs: whatever has intellect realizes a non-static program (some
transition leads to a different state: having intellect requires a
computational process), and some altogether immaterial bearer realizes a static program. -/
def ComputationalExclusion (F : Frame B α Q K E) (HasIntellect : B → Prop)
    (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop) : Prop :=
  (∀ x, HasIntellect x → ¬ Static (F.org x)) ∧
    ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ Static (F.org z)

/-- What (b) needs: whatever has intellect has understanding-causing
(brain-equivalent) causal powers, and some altogether immaterial bearer has
none. `MindCausing k` says the causal-power profile `k` includes such powers. -/
def CausalPowerExclusion (F : Frame B α Q K E) (MindCausing : K → Prop)
    (HasIntellect : B → Prop) (ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop) : Prop :=
  (∀ x, HasIntellect x → MindCausing (F.power x)) ∧
    ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ ¬ MindCausing (F.power z)

/-- What (c) needs: whatever has intellect has states with an etiological
consumer function, and some altogether immaterial bearer has none (no history of
selection or learning). `Selected e` says the profile `e` includes such a
function. -/
def EtiologicalExclusion (F : Frame B α Q K E) (Selected : E → Prop)
    (HasIntellect : B → Prop) (ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop) : Prop :=
  (∀ x, HasIntellect x → Selected (F.func x)) ∧
    ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ ¬ Selected (F.func z)

/-- The full computational-functionalist rival: understanding is fixed by the
program, and the computational exclusion holds. Its first conjunct is what the
room tests; its second is what denies intellect to the altogether immaterial. -/
def ComputationalFunctionalistRival (F : Frame B α Q K E) (HasIntellect : B → Prop)
    (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop) : Prop :=
  ProgramFixesUnderstanding F ∧
    ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf

/-- The full computational-functionalist rival fails. -/
def ComputationalFunctionalistRivalFails (F : Frame B α Q K E) (HasIntellect : B → Prop)
    (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop) : Prop :=
  ¬ ComputationalFunctionalistRival F HasIntellect ComposedOfMatterAndForm ComponentOf

/-- Strength comparison: the full computational-functionalist rival against its
exclusion conjunct, with program functionalism as the proposed difference. No
background. -/
def computationalRivalComparison (F : Frame B α Q K E) (HasIntellect : B → Prop)
    (ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop) : ComparisonSpec where
  stronger := ComputationalFunctionalistRival F HasIntellect ComposedOfMatterAndForm ComponentOf
  weaker := ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf
  delta := ProgramFixesUnderstanding F

/-- The full rival is exactly its exclusion conjunct plus program functionalism. -/
def ComputationalRivalExactDifference : Prop :=
  ∀ (B α Q K E : Type) (F : Frame B α Q K E) (HasIntellect ComposedOfMatterAndForm : B → Prop)
    (ComponentOf : B → B → Prop),
    Equivalence (computationalRivalComparison F HasIntellect ComposedOfMatterAndForm ComponentOf)

/-- Intellect is not closed upward along grades of immateriality: the exact
negation of `IntellectFollowsGradeOfImmateriality`. -/
def GradeClosureFails (HasIntellect : B → Prop) (AtLeastAsImmaterial : B → B → Prop) :
    Prop :=
  ¬ IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial

/-- The common shape of the three exclusions: a necessary condition of intellect
that some altogether immaterial bearer lacks, together with the case's own
premises that something has intellect and that the altogether immaterial is at
the top grade, denies upward closure. -/
theorem gradeClosureFails_of_exclusion {HasIntellect ComposedOfMatterAndForm N : B → Prop}
    {ComponentOf AtLeastAsImmaterial : B → B → Prop}
    (hNec : ∀ x, HasIntellect x → N x)
    (hLack : ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ ¬ N z)
    (hSome : SomeBeingHasIntellect HasIntellect)
    (hMax : AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial) :
    GradeClosureFails HasIntellect AtLeastAsImmaterial := by
  intro hFollows
  obtain ⟨z, ⟨hz, hzc⟩, hN⟩ := hLack
  obtain ⟨y, hy⟩ := hSome
  exact hN (hNec z (hFollows z y hy (hMax z hz hzc y)))

/-- The same shape refutes the source reading directly, with no further premise. -/
theorem notImmaterialIsIntellectual_of_exclusion
    {HasIntellect ComposedOfMatterAndForm N : B → Prop} {ComponentOf : B → B → Prop}
    (hNec : ∀ x, HasIntellect x → N x)
    (hLack : ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ ¬ N z) :
    ¬ ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf := by
  intro h
  obtain ⟨z, ⟨hz, hzc⟩, hN⟩ := hLack
  exact hN (hNec z (h z hz hzc))

/-! ## Controls: joint models and re-presentation probes -/

/-- The joint models and probes of this batch, as one premise-free proposition.

1. SAME_FORMAL_STRUCTURE_2 does not imply SAME_FORMAL_STRUCTURE_1.
2. The systems reply: program functionalism, the speaker's understanding, the
   room verdict and internalization hold, inheritance and bearer
   identification fail, some realized system understands while the man does
   not (omission control for inheritance at the program-functionalism step),
   the man behaves exactly as the speaker (UNDERSTANDING_2 without
   UNDERSTANDING_1), and every state of the man's whole program is reachable.
3. Omission control for internalization: program functionalism, the case
   facts and inheritance hold, with a realized system distinct from its
   realizer that does not run the speaker's program.
4. The room with bearer identification is jointly satisfiable with (b) and (c),
   each supervenience biting on a pair of distinct understanders that share
   the relevant profile; program functionalism fails there.
5. Swampman separation: (b) without (c), and (c) without (b).
6. The room, (b), (c), all three exclusions, something with intellect and the
   altogether immaterial at the top grade hold, program functionalism fails
   (so the computational exclusion holds without the full rival), and grade
   closure fails.
7. The room, (b), (c), something with intellect, the top grade, grade closure
   and the source reading hold, with an altogether immaterial bearer.
8. Re-presentation probe: with the frame's profiles free, each exclusion is
   satisfiable over given intellect, composition and component predicates
   exactly when some altogether immaterial bearer lacks intellect.
9. The symmetric probe on the case side: with the grade order free and
   something having intellect, grade closure plus the top-grade premise is
   satisfiable, by a preorder, exactly when the source reading holds.
10. A joint model of the four premises of the inheritance refutation.
11. Conjunct 6 again with the UNDERSTANDING_1 / HAS_INTELLECT_1 bridges in both
    directions (understanding something implies intellect; intellect implies
    understanding something).
12. Conjunct 7 again with the same two bridges. -/
def ChineseRoomControls : Prop :=
  (∃ P Q : Program Bool, SameBehaviour P Q ∧ ¬ SameProgram P Q) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Unit Unit) (man speaker : B),
    ProgramFixesUnderstanding F ∧ SpeakerUnderstands F speaker () ∧ RoomVerdict F man () ∧
    Internalization F man speaker ∧ ¬ UnderstandingInherits F ∧
    ¬ BearerIdentification F man speaker ∧ SystemsReplyPrice F man () ∧
    BehavesAsUnderstander F man () ∧
    ∀ s, ∃ w, (F.org man).dfa.evalFrom (F.org man).dfa.start w = s) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Unit Unit) (man speaker : B),
    ProgramFixesUnderstanding F ∧ SpeakerUnderstands F speaker () ∧ RoomVerdict F man () ∧
    UnderstandingInherits F ∧ ¬ Internalization F man speaker ∧
    ∃ s x, s ≠ x ∧ F.realizedIn s x) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Nat Nat) (man speaker : B),
    BearerIdentification F man speaker ∧ SpeakerUnderstands F speaker () ∧
    RoomVerdict F man () ∧ CausalPowersFixUnderstanding F ∧
    ConsumerFunctionFixesUnderstanding F ∧ ¬ ProgramFixesUnderstanding F ∧
    (∃ x y, x ≠ y ∧ F.power x = F.power y ∧ F.Understands x () ∧ F.Understands y ()) ∧
    (∃ x y, x ≠ y ∧ F.func x = F.func y ∧ F.Understands x () ∧ F.Understands y ())) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Nat Nat),
    CausalPowersFixUnderstanding F ∧ ¬ ConsumerFunctionFixesUnderstanding F) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Nat Nat),
    ConsumerFunctionFixesUnderstanding F ∧ ¬ CausalPowersFixUnderstanding F) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Nat Nat) (MindCausing Selected : Nat → Prop)
      (HasIntellect ComposedOfMatterAndForm : B → Prop)
      (ComponentOf AtLeastAsImmaterial : B → B → Prop) (man speaker : B),
    BearerIdentification F man speaker ∧ SpeakerUnderstands F speaker () ∧
    RoomVerdict F man () ∧ CausalPowersFixUnderstanding F ∧
    ConsumerFunctionFixesUnderstanding F ∧
    ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf ∧
    CausalPowerExclusion F MindCausing HasIntellect ComposedOfMatterAndForm ComponentOf ∧
    EtiologicalExclusion F Selected HasIntellect ComposedOfMatterAndForm ComponentOf ∧
    ¬ ProgramFixesUnderstanding F ∧
    SomeBeingHasIntellect HasIntellect ∧
    AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial ∧
    GradeClosureFails HasIntellect AtLeastAsImmaterial) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Nat Nat)
      (HasIntellect ComposedOfMatterAndForm : B → Prop)
      (ComponentOf AtLeastAsImmaterial : B → B → Prop) (man speaker : B),
    BearerIdentification F man speaker ∧ SpeakerUnderstands F speaker () ∧
    RoomVerdict F man () ∧ CausalPowersFixUnderstanding F ∧
    ConsumerFunctionFixesUnderstanding F ∧
    SomeBeingHasIntellect HasIntellect ∧
    AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial ∧
    IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial ∧
    ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf ∧
    ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z) ∧
  (∀ (B : Type) (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop),
    ((∃ F : Frame B Bool Unit Unit Unit,
        ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf) ↔
      ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ ¬ HasIntellect z) ∧
    ((∃ (F : Frame B Bool Unit Prop Unit) (MindCausing : Prop → Prop),
        CausalPowerExclusion F MindCausing HasIntellect ComposedOfMatterAndForm ComponentOf) ↔
      ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ ¬ HasIntellect z) ∧
    ((∃ (F : Frame B Bool Unit Unit Prop) (Selected : Prop → Prop),
        EtiologicalExclusion F Selected HasIntellect ComposedOfMatterAndForm ComponentOf) ↔
      ∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z ∧ ¬ HasIntellect z)) ∧
  (∀ (B : Type) (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop),
    SomeBeingHasIntellect HasIntellect →
    ((∃ AtLeastAsImmaterial : B → B → Prop,
        (∀ x, AtLeastAsImmaterial x x) ∧
        (∀ x y z, AtLeastAsImmaterial x y → AtLeastAsImmaterial y z → AtLeastAsImmaterial x z) ∧
        IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial ∧
        AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
          AtLeastAsImmaterial) ↔
      ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf)) ∧
  (∃ (B : Type) (F : Frame B Bool Unit Unit Unit) (man speaker : B),
    SpeakerUnderstands F speaker () ∧ RoomVerdict F man () ∧
    Internalization F man speaker ∧ UnderstandingInherits F) ∧
  (∃ (B : Type) (F : Frame B Bool Bool Nat Nat) (MindCausing Selected : Nat → Prop)
      (HasIntellect ComposedOfMatterAndForm : B → Prop)
      (ComponentOf AtLeastAsImmaterial : B → B → Prop) (man speaker : B),
    BearerIdentification F man speaker ∧ SpeakerUnderstands F speaker true ∧
    RoomVerdict F man true ∧ CausalPowersFixUnderstanding F ∧
    ConsumerFunctionFixesUnderstanding F ∧
    ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf ∧
    CausalPowerExclusion F MindCausing HasIntellect ComposedOfMatterAndForm ComponentOf ∧
    EtiologicalExclusion F Selected HasIntellect ComposedOfMatterAndForm ComponentOf ∧
    SomeBeingHasIntellect HasIntellect ∧
    AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial ∧
    GradeClosureFails HasIntellect AtLeastAsImmaterial ∧
    (∀ x q, F.Understands x q → HasIntellect x) ∧ (∀ x, HasIntellect x → ∃ q, F.Understands x q)) ∧
  (∃ (B : Type) (F : Frame B Bool Bool Nat Nat)
      (HasIntellect ComposedOfMatterAndForm : B → Prop)
      (ComponentOf AtLeastAsImmaterial : B → B → Prop) (man speaker : B),
    BearerIdentification F man speaker ∧ SpeakerUnderstands F speaker true ∧
    RoomVerdict F man true ∧ CausalPowersFixUnderstanding F ∧
    ConsumerFunctionFixesUnderstanding F ∧
    SomeBeingHasIntellect HasIntellect ∧
    AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial ∧
    IntellectFollowsGradeOfImmateriality HasIntellect AtLeastAsImmaterial ∧
    ImmaterialIsIntellectualReading ComposedOfMatterAndForm HasIntellect ComponentOf ∧
    (∃ z, AltogetherImmaterial ComposedOfMatterAndForm ComponentOf z) ∧
    (∀ x q, F.Understands x q → HasIntellect x) ∧ (∀ x, HasIntellect x → ∃ q, F.Understands x q))

end TruthCore.Alternatives.ChineseRoom
