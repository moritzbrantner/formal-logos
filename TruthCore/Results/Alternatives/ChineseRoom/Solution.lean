module

public import TruthCore.Alternatives.ChineseRoomModels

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
speaker's program, the speaker's understanding and the room verdict form a
case of the room constraint, which is the exact negation of the rival's first
conjunct (`roomConstraint_iff`). -/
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
  obtain ⟨s, -, -, hs, hp⟩ := hInternal
  exact hVerdict (hInherit s man q hs ((hFix s speaker q hp).2 hSpeaker))

/-- Near-transcription (instantiation of program functionalism at the realized
system). The systems reply's price: whoever keeps program functionalism together with
the speaker's understanding, the verdict and internalization is committed to a
bearer other than the man, wholly realized by his activity, that understands
while he does not. -/
theorem systemsReplyPrice (F : Frame B α Q K E) (man speaker : B) (q : Q)
    (hFix : ProgramFixesUnderstanding F) (hSpeaker : SpeakerUnderstands F speaker q)
    (hVerdict : RoomVerdict F man q) (hInternal : Internalization F man speaker) :
    SystemsReplyPrice F man q := by
  obtain ⟨s, hne, -, hs, hp⟩ := hInternal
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

/-- The computational exclusion, with the case's own premises that something has
intellect and that the altogether immaterial is at the top grade, denies grade
closure: the contrapositive of the case's grade argument. The exclusion
re-presents the negation of the source reading once the profiles are free
(controls conjunct 8), so the route relocates the dispute into it, as the case's
grade argument relocates it into grade closure (conjunct 9). -/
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

/-- The causal-power exclusion denies grade closure with the same two case
premises (contrapositive of the case's grade argument; relocation as above). -/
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

/-- The etiological exclusion denies grade closure with the same two case
premises (contrapositive of the case's grade argument; relocation as above). -/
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

open TruthCore.Alternatives.ChineseRoom.Models

theorem chineseRoomControls : ChineseRoomControls := by
  refine ⟨⟨oneState, twoState, behaviour_not_program⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- systems reply
    refine ⟨RoomBearer, systemsModel, .man, .speaker,
      programFixes_of_cls systemsModel clsSystems (fun _ => rfl) (fun _ _ => Iff.rfl),
      rfl, by room_simp, ⟨.sys, by room_simp, by room_simp, ⟨rfl, rfl⟩, sameProgram_refl _⟩,
      ?_, ?_, ?_, ?_⟩
    · intro h
      exact absurd (h .sys .man () ⟨rfl, rfl⟩ rfl) (by room_simp)
    · intro h
      exact absurd (sameProgram_prog h) (by room_simp)
    · exact ⟨.sys, by room_simp, ⟨rfl, rfl⟩, rfl, by room_simp⟩
    · exact ⟨⟨.speaker, rfl, wholeMan_sameBehaviour⟩, wholeMan_reachable⟩
  · -- omission of internalization
    refine ⟨RoomBearer, notesModel, .man, .speaker,
      programFixes_of_cls notesModel clsSystems (fun _ => rfl) (fun _ _ => Iff.rfl),
      rfl, by room_simp, ?_, ?_, ⟨.notes, .man, by room_simp, rfl, rfl⟩⟩
    · rintro s x q ⟨rfl, rfl⟩ h
      revert h; room_simp
    · rintro ⟨s, -, -, ⟨rfl, -⟩, h⟩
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
  · -- symmetric probe on the case side
    intro B HasIntellect ComposedOfMatterAndForm ComponentOf hSome
    constructor
    · rintro ⟨AL, -, -, hF, hM⟩ x hx hxc
      obtain ⟨y, hy⟩ := hSome
      exact hF x y hy (hM x hx hxc y)
    · intro hR
      refine ⟨fun x y => (¬ ComposedOfMatterAndForm x ∧ ∀ z, ¬ ComponentOf x z) ∨ x = y,
        fun x => Or.inr rfl, ?_, ?_, ?_⟩
      · rintro x y z (h | rfl) hyz
        · exact Or.inl h
        · exact hyz
      · rintro x y hy (⟨hx, hxc⟩ | rfl)
        · exact hR x hx hxc
        · exact hy
      · intro x hx hxc y
        exact Or.inl ⟨hx, hxc⟩
  · -- joint model of the inheritance refutation's premises
    refine ⟨RoomBearer, inheritanceModel, .man, .speaker, rfl, by room_simp,
      ⟨.speaker2, by room_simp, by room_simp, ⟨rfl, rfl⟩, sameProgram_refl _⟩, ?_⟩
    rintro s x q ⟨rfl, rfl⟩ h
    revert h; room_simp
  · -- conjunct 6 with the bridges
    refine ⟨RoomBearer, bridgeFailModel, fun k => k ≤ 1, fun e => e ≤ 1, humanIntellect, composite,
      componentRoom, gradeRoom, .man, .speaker, sameProgram_refl _, by room_simp, by room_simp,
      causalPowersFix_of_factor bridgeFailModel
        (fun k q => (q = true ∧ k = 0) ∨ (q = false ∧ (k = 0 ∨ k = 1)))
        (fun _ _ => Iff.rfl),
      consumerFix_of_factor bridgeFailModel
        (fun k q => (q = true ∧ k = 0) ∨ (q = false ∧ (k = 0 ∨ k = 1)))
        (fun _ _ => Iff.rfl),
      ⟨?_, .god, ?_, static_staticProgram⟩, ⟨?_, .god, ?_, by decide⟩, ⟨?_, .god, ?_, by decide⟩,
      ⟨.speaker, Or.inl rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl <;> exact not_static_rulebook
    · exact ⟨fun h => h rfl, by room_simp⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl <;> decide
    · exact ⟨fun h => h rfl, by room_simp⟩
    · intro x hx
      rcases hx with rfl | rfl | rfl <;> decide
    · exact ⟨fun h => h rfl, by room_simp⟩
    · intro x hx _ y
      have : x = .god := by by_contra h; exact hx h
      exact Or.inl this
    · intro h
      have := h .god .speaker (Or.inl rfl) (Or.inl rfl)
      revert this
      room_simp
    · intro x q h; cases x <;> cases q <;> revert h <;> room_simp
    · intro x h
      cases x <;> revert h <;> room_simp
  · -- conjunct 7 with the bridges
    refine ⟨RoomBearer, bridgeHoldModel, humanOrGodIntellect, composite,
      componentRoom, gradeRoom, .man, .speaker, sameProgram_refl _, by room_simp, by room_simp,
      causalPowersFix_of_factor bridgeHoldModel
        (fun k q => (q = true ∧ k = 0) ∨ (q = false ∧ (k = 0 ∨ k = 1 ∨ k = 3)))
        (fun _ _ => Iff.rfl),
      consumerFix_of_factor bridgeHoldModel
        (fun k q => (q = true ∧ k = 0) ∨ (q = false ∧ (k = 0 ∨ k = 1 ∨ k = 3)))
        (fun _ _ => Iff.rfl),
      ⟨.speaker, Or.inl (Or.inl rfl)⟩, ?_, ?_, ?_, ⟨.god, fun h => h rfl, by room_simp⟩, ?_, ?_⟩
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
    · intro x q h; cases x <;> cases q <;> revert h <;> room_simp
    · intro x h
      cases x <;> revert h <;> room_simp

end TruthCore.Results.Alternatives.ChineseRoom
