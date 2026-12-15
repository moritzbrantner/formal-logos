module

public import TruthCore.Floor.Vocabulary

/-!
# Models of the floor vocabulary

Two kinds of check on `TruthCore.Floor.Vocabulary`, both by exhibiting a model.

1. **The paired statements can hold together**
   (`paired_statements_jointly_satisfiable`). The laws and the first answer to
   each question do not contradict each other. Which of these answers are
   accepted, assumed or blocked is recorded on the board; several are not
   accepted.
2. **No translation refutes its rival.** Each rival statement holds in some
   model of the vocabulary. So the two laws do not decide against any rival
   stated here; whatever decides must be a premise.

A model shows that a set of statements is consistent in this formal
interpretation. It is no evidence that any of them is true, and no evidence
against the statement the model fails. Most rival models are the base model
with one term changed.
-/

@[expose] public section

namespace TruthCore.Floor.Models

open TruthCore.Floor

/-! ## The models -/

/-- Existence in the base model: the thing `false` exists at both worlds, the
thing `true` at the actual world only. -/
def ex (w x : Bool) : Bool := w || !x

/-- The base model. Two worlds, of which `true` is actual and each is possible
relative to each. Two things: `false` is concrete and exists at both worlds;
`true` is not concrete, exists at the actual world only, changes, is moved and
has reasons. A content is a truth value at each world, and the meaningful
contents are those whose value differs between the worlds. The existence fact
of the thing that exists everywhere is the one reason, for the existence fact
of the other. -/
def base : Vocabulary Bool Bool (Bool → Bool) Unit where
  actual := true
  access := fun _ _ => True
  existsAt := fun w x => ex w x = true
  trueAt := fun w p => p w = true
  neg := fun p w => !p w
  trueAt_neg_neg := fun w p => by
    show (!!p w) = true ↔ p w = true
    cases p w <;> exact Iff.rfl
  existence := fun x w => ex w x
  existsAt_of_trueAt_existence := fun _ _ h => h
  explains := fun _ r f => r = (fun w => ex w false) ∧ f = (fun w => ex w true)
  changes := fun x => x = true
  movedIn := fun x _ => x = true
  concrete := fun x => x = false
  meaningful := fun p => p true ≠ p false
  reason := fun a _ => a = true
  favours := fun a _ => a = true
  irreducible := fun a _ => a = true

/-- Three values for a content: plainly true, plainly false, and a third
status whose reading the model fixes. -/
inductive Tri
  | yes
  | no
  | other

/-- Negation exchanges the plain values and keeps the third. -/
def Tri.neg : Tri → Tri
  | .yes => .no
  | .no => .yes
  | .other => .other

theorem Tri.neg_neg (p : Tri) : p.neg.neg = p := by
  cases p <;> rfl

/-- A model with one world, one thing and three contents, all meaningful,
given which of the three values count as true. -/
def tri (isTrue : Tri → Prop) : Vocabulary Unit Unit Tri Unit where
  actual := ()
  access := fun _ _ => True
  existsAt := fun _ _ => True
  trueAt := fun _ p => isTrue p
  neg := Tri.neg
  trueAt_neg_neg := fun _ p => by rw [Tri.neg_neg]
  existence := fun _ => .yes
  existsAt_of_trueAt_existence := fun _ _ _ => trivial
  explains := fun _ _ _ => False
  changes := fun _ => False
  movedIn := fun _ _ => False
  concrete := fun _ => False
  meaningful := fun _ => True
  reason := fun _ _ => False
  favours := fun _ _ => False
  irreducible := fun _ _ => False

/-- The third value read as both true and false. -/
def glut : Vocabulary Unit Unit Tri Unit :=
  tri fun p => p = .yes ∨ p = .other

/-- The third value read as neither true nor false. -/
def gap : Vocabulary Unit Unit Tri Unit :=
  tri fun p => p = .yes

/-- A model in which a thing exists and no content is true. The premise
`ExistenceFactsTrue` fails in it. -/
def nothingTrue : Vocabulary Unit Unit Unit Unit where
  actual := ()
  access := fun _ _ => True
  existsAt := fun _ _ => True
  trueAt := fun _ _ => False
  neg := id
  trueAt_neg_neg := fun _ _ => Iff.rfl
  existence := fun _ => ()
  existsAt_of_trueAt_existence := fun _ _ h => h.elim
  explains := fun _ _ _ => False
  changes := fun _ => False
  movedIn := fun _ _ => False
  concrete := fun _ => True
  meaningful := fun _ => True
  reason := fun _ _ => False
  favours := fun _ _ => False
  irreducible := fun _ _ => False

/-! ## The paired statements hold together -/

theorem base_existenceFactsTrue : ExistenceFactsTrue base :=
  fun _ _ h => h

theorem base_someContingentExistence : SomeContingentExistence base :=
  ⟨true, rfl, false, trivial, Bool.false_ne_true⟩

theorem base_contingentExistenceHasAncestor : ContingentExistenceHasAncestor base := by
  intro x hx
  cases x with
  | false =>
    obtain ⟨_, v, _, hv⟩ := hx
    exact absurd (show ex v false = true by cases v <;> rfl) hv
  | true => exact ⟨false, Relation.TransGen.single ⟨rfl, rfl⟩, Or.inl rfl⟩

theorem base_bivalence : Bivalence base := by
  intro p _
  show p true = true ∨ (!p true) = true
  cases p true
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem base_meaningClosedUnderNegation : MeaningClosedUnderNegation base := by
  intro p h h'
  apply h
  have h'' : (!p true) = (!p false) := h'
  revert h''
  cases p true <;> cases p false <;> intro h'' <;> first | rfl | exact Bool.noConfusion h''

/-- The first answer to each question holds in one model, together with the
premise from existence to truth. A fact about one formal model: the statements
are consistent with each other and with the laws of the vocabulary. It is no
evidence that any of them is true. -/
def JointlySatisfiable : Prop :=
  ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
    ExistenceFactsTrue V ∧ SomethingIsTrue V ∧ NonContradiction V ∧ Bivalence V ∧
    SomethingExists V ∧ SomeContingentExistence V ∧ SomethingChanges V ∧
    SomethingIsMoved V ∧ SomethingConcreteExists V ∧ ThereAreReasons V ∧
    ThereAreFavouringReasons V ∧ ThereAreNormativeReasons V ∧
    MeaningClosedUnderNegation V ∧ ContingentExistenceHasAncestor V

/-- The base model satisfies all of them. In that model no predicate is
constant: some thing is concrete and some is not, some content is meaningful
and some is not, and so on. -/
theorem paired_statements_jointly_satisfiable : JointlySatisfiable := by
  unfold JointlySatisfiable
  refine ⟨base, base_existenceFactsTrue, ⟨fun _ => true, rfl⟩, ?_, base_bivalence,
    ⟨true, rfl⟩, base_someContingentExistence, ⟨true, rfl⟩, ⟨true, (), rfl⟩,
    ⟨false, rfl, rfl⟩, ⟨true, fun _ => true, rfl⟩, ⟨true, fun _ => true, rfl, rfl⟩,
    ⟨true, fun _ => true, ⟨rfl, rfl⟩, rfl⟩, base_meaningClosedUnderNegation,
    base_contingentExistenceHasAncestor⟩
  rintro p ⟨ht, hf⟩
  have ht' : p true = true := ht
  have hf' : (!p true) = true := hf
  rw [ht'] at hf'
  exact Bool.noConfusion hf'

/-- The base model is not degenerate in the terms the statements use. -/
theorem base_not_constant :
    (∃ x, base.concrete x) ∧ (∃ x, ¬ base.concrete x) ∧
      (∃ p, base.meaningful p) ∧ (∃ p, ¬ base.meaningful p) ∧
      (∃ x, base.changes x) ∧ (∃ x, ¬ base.changes x) :=
  ⟨⟨false, rfl⟩, ⟨true, Bool.noConfusion⟩, ⟨fun w => w, Bool.noConfusion⟩,
    ⟨fun _ => true, fun h => h rfl⟩, ⟨true, rfl⟩, ⟨false, Bool.noConfusion⟩⟩

/-! ## Each rival has a model -/

/-- "No content is true" has a model in which something exists. The law on
existence facts does not decide against it; the premise `ExistenceFactsTrue`
would, and that premise is what this rival denies. -/
theorem nothingIsTrue_has_model :
    ∃ V : Vocabulary Unit Unit Unit Unit,
      NothingIsTrue V ∧ SomethingExists V ∧ ¬ ExistenceFactsTrue V :=
  ⟨nothingTrue, fun _ h => h, ⟨(), trivial⟩, fun h => h () () trivial⟩

/-- Dialetheism has a model that is not trivial: some content is true together
with its negation, every content is true or false, and some content is not
true. So in this vocabulary a contradiction can be true without everything
being true. -/
theorem dialetheism_has_nontrivial_model :
    ∃ V : Vocabulary Unit Unit Tri Unit, Dialetheism V ∧ Bivalence V ∧ ¬ Triviality V := by
  refine ⟨glut, ⟨.other, Or.inr rfl, Or.inr rfl⟩, ?_, fun h => ?_⟩
  · intro p _
    cases p
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
  · have h' : Tri.no = Tri.yes ∨ Tri.no = Tri.other := h .no
    cases h' with
    | inl h => cases h
    | inr h => cases h

/-- The gap rival has a model without contradiction: some meaningful content
is neither true nor false, and none is both. -/
theorem gap_has_model :
    ∃ V : Vocabulary Unit Unit Tri Unit, SomeGap V ∧ NonContradiction V := by
  refine ⟨gap, ⟨.other, trivial, fun h => ?_, fun h => ?_⟩, ?_⟩
  · cases (h : Tri.other = Tri.yes)
  · cases (h : Tri.other.neg = Tri.yes)
  · rintro p ⟨ht, hf⟩
    have ht' : p = Tri.yes := ht
    have hf' : p.neg = Tri.yes := hf
    rw [ht'] at hf'
    cases hf'

/-- The restriction of bivalence to meaningful contents does work: there is a
model in which every meaningful content is true or false, meaning is closed
under negation, no content is both, and a content that is not meaningful is
neither true nor false. Whoever holds that some strings say nothing can hold
bivalence in this sense. -/
theorem bivalence_with_meaningless_content :
    ∃ V : Vocabulary Unit Unit Tri Unit,
      Bivalence V ∧ MeaningClosedUnderNegation V ∧ NonContradiction V ∧
        ∃ p, ¬ V.meaningful p ∧ ¬ IsTrue V p ∧ ¬ IsFalse V p := by
  refine ⟨{ gap with meaningful := fun p => p ≠ .other }, ?_, ?_, ?_,
    .other, fun h => h rfl, fun h => ?_, fun h => ?_⟩
  · intro p hp
    cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hp
  · intro p hp h
    cases p
    · cases h
    · cases h
    · exact hp rfl
  · rintro p ⟨ht, hf⟩
    have ht' : p = Tri.yes := ht
    have hf' : p.neg = Tri.yes := hf
    rw [ht'] at hf'
    cases hf'
  · cases (h : Tri.other = Tri.yes)
  · cases (h : Tri.other.neg = Tri.yes)

/-- "Nothing exists" has a model in which some content is still true. -/
theorem nothingExists_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingExists V ∧ SomethingIsTrue V :=
  ⟨{ base with
      existsAt := fun _ _ => False
      existence := fun _ _ => false
      existsAt_of_trueAt_existence := fun _ _ h => Bool.false_ne_true h },
    fun _ h => h, fun _ => true, rfl⟩

/-- "No existence fact is contingent" has a model in which something exists,
whatever exists does so at every possible world, and the premise from
existence to truth holds. -/
theorem noContingentExistence_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      NoContingentExistenceFact V ∧ NoContingentExistence V ∧ SomethingExists V ∧
        ExistenceFactsTrue V :=
  ⟨{ base with
      existsAt := fun _ _ => True
      existence := fun _ _ => true
      existsAt_of_trueAt_existence := fun _ _ _ => trivial },
    fun _ ⟨_, _, _, hn⟩ => hn rfl, fun _ _ _ _ => trivial, ⟨true, trivial⟩, fun _ _ _ => rfl⟩

/-- Without the premise from existence to truth, a contingent existence fact
and "whatever exists, exists at every possible world" hold together: the thing
exists at both worlds and its existence fact is true at one only. So for
whoever denies the premise the two are not answers to one question. -/
theorem contingent_fact_without_contingent_thing :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      SomeContingentExistence V ∧ NoContingentExistence V ∧ ¬ ExistenceFactsTrue V :=
  ⟨{ base with
      existsAt := fun _ _ => True
      existsAt_of_trueAt_existence := fun _ _ _ => trivial },
    ⟨true, rfl, false, trivial, Bool.false_ne_true⟩, fun _ _ _ _ => trivial,
    fun h => Bool.false_ne_true (h false true trivial)⟩

/-- "Nothing changes" has a model in which something exists. -/
theorem nothingChanges_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingChanges V ∧ SomethingExists V :=
  ⟨{ base with changes := fun _ => False }, fun _ h => h, true, rfl⟩

/-- "Nothing is moved" has a model in which something changes. The vocabulary
does not carry change to motion; that passage is a premise. -/
theorem nothingIsMoved_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NothingIsMoved V ∧ SomethingChanges V :=
  ⟨{ base with movedIn := fun _ _ => False }, fun _ _ h => h, true, rfl⟩

/-- "Only what is not concrete exists" has a model in which the concrete is
not empty: one candidate is concrete and does not exist, and the one that
exists is not concrete. -/
theorem onlyNonConcreteExist_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      OnlyNonConcreteExist V ∧ ∃ x, V.concrete x :=
  ⟨{ base with
      existsAt := fun _ x => x = false
      existence := fun x _ => !x
      existsAt_of_trueAt_existence := fun _ x h => by
        cases x
        · rfl
        · exact absurd (h : (!true) = true) Bool.false_ne_true
      concrete := fun x => x = true },
    ⟨⟨false, rfl⟩, fun _ hx hc => Bool.false_ne_true (hx.symm.trans hc)⟩, true, rfl⟩

/-- The thin denial of reasons has a model. -/
theorem noReasons_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NoReasons V :=
  ⟨{ base with reason := fun _ _ => False }, fun _ _ h => h⟩

/-- The thin denial of reasons leaves favouring open: there is a model in
which no thing has a reason in the thin sense and something still counts in
favour of a belief. So the thin denial does not entail that nothing favours a
belief. That it leaves no reason in any of the three senses is
`noFavouringReasons_of_noReasons` with
`noNormativeReasons_of_noFavouringReasons`. The reliable faculty named in the
header of the vocabulary is the intended reading of such favouring; the model
does not represent it. -/
theorem noReasons_with_favouring_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NoReasons V ∧ ∃ a p, V.favours a p :=
  ⟨{ base with reason := fun _ _ => False }, fun _ _ h => h, true, fun _ => true, rfl⟩

/-- Being called a reason and favouring are independent: there is a model in
which there are reasons in the thin sense and nothing favours any belief. So
the denial of favouring is weaker than the thin denial, and an argument
against the thin denial does not reach it. -/
theorem noFavouringReasons_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, NoFavouringReasons V ∧ ThereAreReasons V :=
  ⟨{ base with favours := fun _ _ => False }, fun _ _ h => h.2,
    true, fun _ => true, rfl⟩

/-- Favouring and irreducibility are independent: there is a model in which
some reason favours belief and none does so irreducibly. -/
theorem reducibleFavouring_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, ReducibleFavouring V :=
  ⟨{ base with irreducible := fun _ _ => False },
    ⟨true, fun _ => true, rfl, rfl⟩, fun _ _ h => h.2⟩

/-- "Some meaningful content has a negation that is not meaningful" has a
model. -/
theorem meaning_not_closed_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit, SomeMeaningfulNegationNotMeaningful V :=
  ⟨{ base with meaningful := fun p => p true = true },
    fun _ => true, rfl, Bool.false_ne_true⟩

/-- A brute contingent existence has a model in which explanation is not
empty: one contingent existence fact has no reason at all, and another
content has one. -/
theorem bruteContingentExistence_has_model :
    ∃ V : Vocabulary Bool Bool (Bool → Bool) Unit,
      SomeBruteContingentExistence V ∧ ∃ r f, V.explains V.actual r f := by
  refine ⟨{ base with explains := fun _ r f => r = (fun _ => true) ∧ f = (fun w => !w) },
    ⟨true, ⟨rfl, false, trivial, Bool.false_ne_true⟩, fun r h => ?_⟩,
    fun _ => true, fun w => !w, rfl, rfl⟩
  have h' : ex true true = !true := congrFun h.2 true
  exact Bool.noConfusion h'

end TruthCore.Floor.Models
