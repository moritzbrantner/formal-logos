module

public import TruthCore.Alternatives.ChineseRoom

/-! The Chinese room against three physicalist accounts of understanding, and
what each account needs to deny that intellect follows the grade of
immateriality (analyst formulation; attribution deferred). No theorem asserts
that anything understands, that the room verdict is true, or that any rival is
true or false outright. See `docs/notes/chinese-room.md`. -/

@[expose] public section

namespace TruthCore.Results.Alternatives.ChineseRoom

open TruthCore.Alternatives.ChineseRoom
open TruthCore.Causality.Round4Revisited
open TruthCore.Latin.Aquinas.SummaTheologiae

variable {B α Q K E : Type}

/-! ## The room against computational functionalism -/

/-- Near-transcription (instantiation): with the man himself realizing the
speaker's program, the speaker's understanding and the room verdict are an
instance of the room constraint, which is the exact negation of the rival's
first conjunct (`roomConstraint_iff`). -/
theorem roomRefutesComputationalRivalByIdentification (F : Frame B α Q K E)
    (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (man speaker : B) (q : Q)
    (hSpeaker : SpeakerUnderstands F speaker q) (hVerdict : RoomVerdict F man q)
    (hIdent : BearerIdentification F man speaker) :
    ComputationalFunctionalistRivalFails F HasIntellect ComposedOfMatterAndForm ComponentOf := by
  rintro ⟨hFix, -⟩
  exact hVerdict ((hFix man speaker q hIdent).2 hSpeaker)

/-- Searle's internalization version: a system other than the man, wholly
realized by his activity, runs the speaker's program; program functionalism
makes it understand; inheritance passes that understanding to the man, against
the verdict. Only the rival's first conjunct is used. -/
theorem roomRefutesComputationalRivalByInheritance (F : Frame B α Q K E)
    (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (man speaker : B) (q : Q)
    (hSpeaker : SpeakerUnderstands F speaker q) (hVerdict : RoomVerdict F man q)
    (hInternal : Internalization F man speaker) (hInherit : UnderstandingInherits F) :
    ComputationalFunctionalistRivalFails F HasIntellect ComposedOfMatterAndForm ComponentOf := by
  rintro ⟨hFix, -⟩
  obtain ⟨s, -, hs, hp⟩ := hInternal
  exact hVerdict (hInherit s man q hs ((hFix s speaker q hp).2 hSpeaker))

/-- The systems reply's price: whoever keeps program functionalism together with
the speaker's understanding, the verdict and internalization is committed to a
bearer other than the man, wholly realized by his activity, that understands
while he does not. -/
theorem systemsReplyPrice (F : Frame B α Q K E) (man speaker : B) (q : Q)
    (hFix : ProgramFixesUnderstanding F) (hSpeaker : SpeakerUnderstands F speaker q)
    (hVerdict : RoomVerdict F man q) (hInternal : Internalization F man speaker) :
    SystemsReplyPrice F man q := by
  obtain ⟨s, hne, hs, hp⟩ := hInternal
  exact ⟨s, hne, hs, (hFix s speaker q hp).2 hSpeaker, hVerdict⟩

/-- Near-transcription (projection), the strength registration: the full
computational-functionalist rival implies its exclusion conjunct. -/
theorem computationalExclusionOfRival (F : Frame B α Q K E)
    (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (h : ComputationalFunctionalistRival F HasIntellect ComposedOfMatterAndForm ComponentOf) :
    ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf :=
  h.2

/-- The full computational-functionalist rival is exactly its exclusion
conjunct together with program functionalism (premise-free equivalence
certificate for the strength comparison). -/
theorem computationalRivalExactDifference : ComputationalRivalExactDifference := by
  intro B α Q K E F HasIntellect ComposedOfMatterAndForm ComponentOf
  exact And.comm

/-! ## What each account needs to deny grade closure -/

/-- Near-transcription (instantiation of `gradeClosureFails_of_exclusion`):
the computational exclusion, with the case's own premises that something has
intellect and that the altogether immaterial is at the top grade, denies grade
closure. -/
theorem gradeClosureFailsComputational (F : Frame B α Q K E)
    (HasIntellect ComposedOfMatterAndForm : B → Prop)
    (ComponentOf AtLeastAsImmaterial : B → B → Prop)
    (hExcl : ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf)
    (hSome : SomeBeingHasIntellect HasIntellect)
    (hMax : AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial) :
    GradeClosureFails HasIntellect AtLeastAsImmaterial := by
  obtain ⟨hNec, z, hz, hs⟩ := hExcl
  exact gradeClosureFails_of_exclusion (N := fun x => ¬ Static (F.org x)) hNec
    ⟨z, hz, fun h => h hs⟩ hSome hMax

/-- Near-transcription (instantiation): the causal-power exclusion denies grade
closure with the same two case premises. -/
theorem gradeClosureFailsCausalPower (F : Frame B α Q K E) (MindCausing : K → Prop)
    (HasIntellect ComposedOfMatterAndForm : B → Prop)
    (ComponentOf AtLeastAsImmaterial : B → B → Prop)
    (hExcl : CausalPowerExclusion F MindCausing HasIntellect ComposedOfMatterAndForm ComponentOf)
    (hSome : SomeBeingHasIntellect HasIntellect)
    (hMax : AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial) :
    GradeClosureFails HasIntellect AtLeastAsImmaterial :=
  gradeClosureFails_of_exclusion (N := fun x => MindCausing (F.power x)) hExcl.1 hExcl.2
    hSome hMax

/-- Near-transcription (instantiation): the etiological exclusion denies grade
closure with the same two case premises. -/
theorem gradeClosureFailsEtiological (F : Frame B α Q K E) (Selected : E → Prop)
    (HasIntellect ComposedOfMatterAndForm : B → Prop)
    (ComponentOf AtLeastAsImmaterial : B → B → Prop)
    (hExcl : EtiologicalExclusion F Selected HasIntellect ComposedOfMatterAndForm ComponentOf)
    (hSome : SomeBeingHasIntellect HasIntellect)
    (hMax : AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial) :
    GradeClosureFails HasIntellect AtLeastAsImmaterial :=
  gradeClosureFails_of_exclusion (N := fun x => Selected (F.func x)) hExcl.1 hExcl.2
    hSome hMax

/-! ## Finite models -/

/-- Bearers of the finite models: two native speakers, the man in the room, the
system he runs, his notes, an intrinsic duplicate of a speaker with no history
(swampman), and an altogether immaterial bearer. -/
inductive RoomBearer
  | speaker | speaker2 | man | sys | notes | swamp | god
  deriving DecidableEq

/-- A static program: one state that never changes. -/
def staticProgram : Program Bool := ⟨Unit, ⟨fun _ _ => (), (), ∅⟩⟩

/-- The rulebook program: two states, flipped by the symbol `true`. -/
def rulebookProgram : Program Bool := ⟨Bool, ⟨fun s a => xor s a, false, {true}⟩⟩

/-- The man's whole program: the rulebook's states together with a second,
unaffected component (his English competence). Same behaviour as the rulebook,
different transition structure. -/
def wholeManProgram : Program Bool :=
  ⟨Bool × Bool, ⟨fun p a => (xor p.1 a, p.2), (false, false), {p | p.1 = true}⟩⟩

/-- The three programs, indexed. -/
def prog : Fin 3 → Program Bool
  | 0 => staticProgram
  | 1 => rulebookProgram
  | 2 => wholeManProgram

theorem static_staticProgram : Static staticProgram := fun _ _ => rfl

theorem not_static_rulebook : ¬ Static rulebookProgram := fun h => by
  have := h false true
  simp [rulebookProgram] at this

theorem not_equiv_unit_bool (g : Unit ≃ Bool) : False :=
  Bool.noConfusion (g.symm.injective (Subsingleton.elim (g.symm true) (g.symm false)))

theorem not_equiv_unit_pair (g : Unit ≃ Bool × Bool) : False :=
  absurd (g.symm.injective (Subsingleton.elim (g.symm (true, true)) (g.symm (false, false))))
    (by decide)

theorem not_equiv_bool_pair (g : Bool ≃ Bool × Bool) : False := by
  have inj : ∀ x y : Bool × Bool, g.symm x = g.symm y → x = y := fun _ _ h => g.symm.injective h
  cases h1 : g.symm (false, false) <;> cases h2 : g.symm (false, true) <;>
    cases h3 : g.symm (true, false) <;>
    first
    | exact absurd (inj _ _ (h1.trans h2.symm)) (by decide)
    | exact absurd (inj _ _ (h1.trans h3.symm)) (by decide)
    | exact absurd (inj _ _ (h2.trans h3.symm)) (by decide)

/-- Distinct indices give programs with no isomorphism (1, 2 and 4 states). -/
theorem sameProgram_prog {i j : Fin 3} (h : SameProgram (prog i) (prog j)) : i = j := by
  obtain ⟨g, -⟩ := h
  match i, j, g with
  | 0, 0, _ => rfl
  | 1, 1, _ => rfl
  | 2, 2, _ => rfl
  | 0, 1, g => exact (not_equiv_unit_bool g).elim
  | 1, 0, g => exact (not_equiv_unit_bool g.symm).elim
  | 0, 2, g => exact (not_equiv_unit_pair g).elim
  | 2, 0, g => exact (not_equiv_unit_pair g.symm).elim
  | 1, 2, g => exact (not_equiv_bool_pair g).elim
  | 2, 1, g => exact (not_equiv_bool_pair g.symm).elim

/-- The man's whole program tracks the rulebook in its first component. -/
theorem wholeMan_fst (w : List Bool) (a b : Bool) :
    (wholeManProgram.dfa.evalFrom (a, b) w).1 = rulebookProgram.dfa.evalFrom a w := by
  induction w generalizing a b with
  | nil => rfl
  | cons x w ih => exact ih _ _

/-- The man's whole program and the rulebook accept the same transcripts. -/
theorem wholeMan_sameBehaviour : SameBehaviour wholeManProgram rulebookProgram := by
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts]
  show (wholeManProgram.dfa.evalFrom (false, false) w).1 = true ↔
    rulebookProgram.dfa.evalFrom false w ∈ ({true} : Set Bool)
  rw [wholeMan_fst]
  exact Iff.rfl

/-- Same behaviour without the same program: one accepting state against two. -/
def oneState : Program Bool := ⟨Unit, ⟨fun _ _ => (), (), Set.univ⟩⟩
/-- Two states, each accepting, that alternate on `true`. -/
def twoState : Program Bool := ⟨Bool, ⟨fun s a => xor s a, false, Set.univ⟩⟩

theorem behaviour_not_program :
    SameBehaviour oneState twoState ∧ ¬ SameProgram oneState twoState := by
  constructor
  · ext w
    simp [oneState, twoState, DFA.mem_accepts]
  · rintro ⟨g, -⟩
    exact not_equiv_unit_bool g


/-- Class of each bearer's program in the systems-reply models. -/
def clsSystems : RoomBearer → Fin 3
  | .speaker => 1 | .speaker2 => 1 | .sys => 1 | .man => 2 | _ => 0

/-- The systems-reply model: the realized system runs the rulebook and
understands; the man's whole program differs from it. -/
def systemsModel : Frame RoomBearer Bool Unit Unit Unit where
  org b := prog (clsSystems b)
  power _ := ()
  func _ := ()
  realizedIn s x := s = .sys ∧ x = .man
  Understands b _ := clsSystems b = 1

theorem programFixes_of_cls (F : Frame RoomBearer Bool Unit K E) (c : RoomBearer → Fin 3)
    (horg : ∀ b, F.org b = prog (c b)) (hU : ∀ b q, F.Understands b q ↔ c b = 1) :
    ProgramFixesUnderstanding F := by
  intro x y q h
  rw [horg, horg] at h
  have := sameProgram_prog h
  simp only [UnderstandsIntrinsically, hU, this]

/-- The internalization omission model: the man's notes are realized by him but
run the static program and understand nothing. -/
def notesModel : Frame RoomBearer Bool Unit Unit Unit where
  org b := prog (clsSystems b)
  power _ := ()
  func _ := ()
  realizedIn s x := s = .notes ∧ x = .man
  Understands b _ := clsSystems b = 1

/-- Causal-power and consumer-function profile of the room models: the two
speakers share one, the man has another, the rest a third. -/
def profileRoom : RoomBearer → ℕ
  | .speaker => 0 | .speaker2 => 0 | .man => 1 | .god => 3 | _ => 2

/-- Program class in the room models: the speakers and the man run the
rulebook (bearer identification), the altogether immaterial bearer is static. -/
def clsRoom : RoomBearer → Fin 3
  | .speaker => 1 | .speaker2 => 1 | .man => 1 | _ => 0

/-- The room model for (b) and (c): understanding follows the shared profile,
which the man lacks although he runs the speakers' program. -/
def roomModel : Frame RoomBearer Bool Unit ℕ ℕ where
  org b := prog (clsRoom b)
  power := profileRoom
  func := profileRoom
  realizedIn _ _ := False
  Understands b _ := profileRoom b = 0

/-- Swampman's intrinsic profile is a speaker's. -/
def powerSwamp : RoomBearer → ℕ
  | .speaker => 0 | .swamp => 0 | .man => 1 | _ => 2

/-- Swampman's consumer-function profile is the man's (no Chinese history). -/
def funcSwamp : RoomBearer → ℕ
  | .speaker => 0 | .swamp => 1 | .man => 1 | _ => 2

/-- Swampman understands: (b) holds and (c) fails. -/
def swampPowersModel : Frame RoomBearer Bool Unit ℕ ℕ where
  org b := prog (clsRoom b)
  power := powerSwamp
  func := funcSwamp
  realizedIn _ _ := False
  Understands b _ := powerSwamp b = 0

/-- Swampman does not understand: (c) holds and (b) fails. -/
def swampFunctionModel : Frame RoomBearer Bool Unit ℕ ℕ where
  org b := prog (clsRoom b)
  power := powerSwamp
  func := funcSwamp
  realizedIn _ _ := False
  Understands b _ := funcSwamp b = 0

theorem causalPowersFix_of_eq (F : Frame RoomBearer Bool Unit ℕ ℕ)
    (h : ∀ b q, F.Understands b q ↔ F.power b = 0) : CausalPowersFixUnderstanding F := by
  intro x y q hxy
  simp only [UnderstandsIntrinsically, h, hxy]

theorem consumerFix_of_eq (F : Frame RoomBearer Bool Unit ℕ ℕ)
    (h : ∀ b q, F.Understands b q ↔ F.func b = 0) : ConsumerFunctionFixesUnderstanding F := by
  intro x y q hxy
  simp only [UnderstandsIntrinsically, h, hxy]

/-- Intellect in the grade models: the humans (and, in the second, the
altogether immaterial bearer). -/
def humanIntellect (b : RoomBearer) : Prop := b = .speaker ∨ b = .speaker2 ∨ b = .man

/-- Everything except `god` is a matter-form composite. -/
def composite (b : RoomBearer) : Prop := b ≠ .god

/-- The system is a component of the man; nothing else is a component. -/
def componentRoom (s x : RoomBearer) : Prop := s = .sys ∧ x = .man

/-- `god` is at the top grade; every bearer is at its own grade. -/
def gradeRoom (x y : RoomBearer) : Prop := x = .god ∨ x = y

/-- Unfold the finite models and decide. -/
local macro "room_simp" : tactic => `(tactic| simp [RoomVerdict, SpeakerUnderstands,
  UnderstandsIntrinsically, systemsModel, notesModel, roomModel, swampPowersModel,
  swampFunctionModel, clsSystems, clsRoom, profileRoom, powerSwamp, funcSwamp, humanIntellect,
  composite, componentRoom, gradeRoom, AltogetherImmaterial])

theorem chineseRoomControls : ChineseRoomControls := by
  refine ⟨⟨oneState, twoState, behaviour_not_program⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- systems reply
    refine ⟨RoomBearer, systemsModel, .man, .speaker,
      programFixes_of_cls systemsModel clsSystems (fun _ => rfl) (fun _ _ => Iff.rfl),
      rfl, by room_simp, ⟨.sys, by room_simp, ⟨rfl, rfl⟩, sameProgram_refl _⟩, ?_, ?_, ?_, ?_⟩
    · intro h
      exact absurd (h .sys .man () ⟨rfl, rfl⟩ rfl) (by room_simp)
    · intro h
      exact absurd (sameProgram_prog h) (by room_simp)
    · exact ⟨.sys, by room_simp, ⟨rfl, rfl⟩, rfl, by room_simp⟩
    · exact ⟨.speaker, rfl, wholeMan_sameBehaviour⟩
  · -- omission of internalization
    refine ⟨RoomBearer, notesModel, .man, .speaker,
      programFixes_of_cls notesModel clsSystems (fun _ => rfl) (fun _ _ => Iff.rfl),
      rfl, by room_simp, ?_, ?_, ⟨.notes, .man, by room_simp, rfl, rfl⟩⟩
    · rintro s x q ⟨rfl, rfl⟩ h
      revert h; room_simp
    · rintro ⟨s, -, ⟨rfl, -⟩, h⟩
      exact absurd (sameProgram_prog h) (by room_simp)
  · -- the room with (b) and (c)
    refine ⟨RoomBearer, roomModel, .man, .speaker, sameProgram_refl _, rfl, by room_simp,
      causalPowersFix_of_eq roomModel (fun _ _ => Iff.rfl),
      consumerFix_of_eq roomModel (fun _ _ => Iff.rfl), ?_,
      ⟨.speaker, .speaker2, by room_simp, rfl, rfl, rfl⟩,
      ⟨.speaker, .speaker2, by room_simp, rfl, rfl, rfl⟩⟩
    intro h
    exact absurd ((h .man .speaker () (sameProgram_refl _)).2 rfl) (by room_simp)
  · -- swampman understands
    refine ⟨RoomBearer, swampPowersModel,
      causalPowersFix_of_eq swampPowersModel (fun _ _ => Iff.rfl), ?_⟩
    intro h
    exact absurd ((h .man .swamp () rfl).2 rfl) (by room_simp)
  · -- swampman does not understand
    refine ⟨RoomBearer, swampFunctionModel,
      consumerFix_of_eq swampFunctionModel (fun _ _ => Iff.rfl), ?_⟩
    intro h
    exact absurd ((h .swamp .speaker () rfl).2 rfl) (by room_simp)
  · -- grade closure fails
    refine ⟨RoomBearer, roomModel, fun k => k ≤ 1, fun e => e ≤ 1, humanIntellect, composite,
      componentRoom, gradeRoom, .man, .speaker, sameProgram_refl _, rfl, by room_simp,
      causalPowersFix_of_eq roomModel (fun _ _ => Iff.rfl),
      consumerFix_of_eq roomModel (fun _ _ => Iff.rfl), ⟨?_, .god, ?_, ?_⟩, ⟨?_, .god, ?_, ?_⟩,
      ⟨?_, .god, ?_, ?_⟩, ?_, ⟨.speaker, Or.inl rfl⟩, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl <;> exact not_static_rulebook
    · exact ⟨fun h => h rfl, by room_simp⟩
    · exact static_staticProgram
    · intro x hx
      rcases hx with rfl | rfl | rfl <;> decide
    · exact ⟨fun h => h rfl, by room_simp⟩
    · decide
    · intro x hx
      rcases hx with rfl | rfl | rfl <;> decide
    · exact ⟨fun h => h rfl, by room_simp⟩
    · decide
    · intro h
      exact absurd ((h .man .speaker () (sameProgram_refl _)).2 rfl) (by room_simp)
    · intro x hx _ y
      have : x = .god := by by_contra h; exact hx h
      exact Or.inl this
    · intro h
      have := h .god .speaker (Or.inl rfl) (Or.inl rfl)
      revert this
      room_simp
  · -- grade closure and the source reading hold
    refine ⟨RoomBearer, roomModel, fun b => humanIntellect b ∨ b = .god, composite,
      componentRoom, gradeRoom, .man, .speaker, sameProgram_refl _, rfl, by room_simp,
      causalPowersFix_of_eq roomModel (fun _ _ => Iff.rfl),
      consumerFix_of_eq roomModel (fun _ _ => Iff.rfl), ⟨.speaker, Or.inl (Or.inl rfl)⟩,
      ?_, ?_, ?_, ⟨.god, fun h => h rfl, by room_simp⟩⟩
    · intro x hx _ y
      have : x = .god := by by_contra h; exact hx h
      exact Or.inl this
    · intro x y hy hxy
      rcases hxy with rfl | rfl
      · exact Or.inr rfl
      · exact hy
    · intro x hx _
      have : x = .god := by by_contra h; exact hx h
      exact Or.inr this
  · -- re-presentation probe
    intro B HasIntellect ComposedOfMatterAndForm ComponentOf
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨F, hNec, z, hz, hs⟩
      exact ⟨z, hz, fun h => hNec z h hs⟩
    · rintro ⟨z, hz, hnz⟩
      classical
      refine ⟨⟨fun x => if x = z then staticProgram else rulebookProgram, fun _ => (),
        fun _ => (), fun _ _ => False, fun _ _ => False⟩, ?_, z, hz, ?_⟩
      · intro x hx
        have hne : x ≠ z := fun h => hnz (h ▸ hx)
        simp only [hne, ite_false]
        exact not_static_rulebook
      · simp only [ite_true]
        exact static_staticProgram
    · rintro ⟨F, M, hNec, z, hz, hm⟩
      exact ⟨z, hz, fun h => hm (hNec z h)⟩
    · rintro ⟨z, hz, hnz⟩
      exact ⟨⟨fun _ => staticProgram, HasIntellect, fun _ => (), fun _ _ => False,
        fun _ _ => False⟩, id, fun _ h => h, z, hz, hnz⟩
    · rintro ⟨F, S, hNec, z, hz, hs⟩
      exact ⟨z, hz, fun h => hs (hNec z h)⟩
    · rintro ⟨z, hz, hnz⟩
      exact ⟨⟨fun _ => staticProgram, fun _ => (), fun x => x ≠ z, fun _ _ => False,
        fun _ _ => False⟩, id, fun x hx h => hnz (h ▸ hx), z, hz, fun h => h rfl⟩

end TruthCore.Results.Alternatives.ChineseRoom
