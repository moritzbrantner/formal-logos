import TruthCore.Alternatives.ChineseRoom

/-! The Chinese room against three physicalist accounts of understanding, and
what each account needs to deny that intellect follows the grade of
immateriality (analyst formulation; attribution deferred). No theorem asserts
that anything understands, that the room verdict is true, or that any rival is
true or false outright. See `docs/notes/chinese-room.md`. -/

namespace TruthCore.Results.Alternatives.ChineseRoom

open TruthCore.Alternatives.ChineseRoom
open TruthCore.Causality.Round4Revisited
open TruthCore.Latin.Aquinas.SummaTheologiae

/-! ## The room against computational functionalism -/

/-- Near-transcription (instantiation): with the man himself realizing the
speaker's program, the speaker's understanding and the room verdict are an
first conjunct (`roomConstraint_iff`). -/
theorem roomRefutesComputationalRivalByIdentification (F : Frame B α Q K E)
    (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (man speaker : B) (q : Q)
    (hSpeaker : SpeakerUnderstands F speaker q) (hVerdict : RoomVerdict F man q)
    (hIdent : BearerIdentification F man speaker) :
    ComputationalFunctionalistRivalFails F HasIntellect ComposedOfMatterAndForm ComponentOf := by
  sorry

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
  sorry

/-- The systems reply's price: whoever keeps program functionalism together with
the speaker's understanding, the verdict and internalization is committed to a
bearer other than the man, wholly realized by his activity, that understands
while he does not. -/
theorem systemsReplyPrice (F : Frame B α Q K E) (man speaker : B) (q : Q)
    (hFix : ProgramFixesUnderstanding F) (hSpeaker : SpeakerUnderstands F speaker q)
    (hVerdict : RoomVerdict F man q) (hInternal : Internalization F man speaker) :
    SystemsReplyPrice F man q := by
  sorry

/-- Near-transcription (projection), the strength registration: the full
computational-functionalist rival implies its exclusion conjunct. -/
theorem computationalExclusionOfRival (F : Frame B α Q K E)
    (HasIntellect ComposedOfMatterAndForm : B → Prop) (ComponentOf : B → B → Prop)
    (h : ComputationalFunctionalistRival F HasIntellect ComposedOfMatterAndForm ComponentOf) :
    ComputationalExclusion F HasIntellect ComposedOfMatterAndForm ComponentOf := by
  sorry

/-- The full computational-functionalist rival is exactly its exclusion
conjunct together with program functionalism (premise-free equivalence
certificate for the strength comparison). -/
theorem computationalRivalExactDifference : ComputationalRivalExactDifference := by
  sorry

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
  sorry

/-- Near-transcription (instantiation): the causal-power exclusion denies grade
closure with the same two case premises. -/
theorem gradeClosureFailsCausalPower (F : Frame B α Q K E) (MindCausing : K → Prop)
    (HasIntellect ComposedOfMatterAndForm : B → Prop)
    (ComponentOf AtLeastAsImmaterial : B → B → Prop)
    (hExcl : CausalPowerExclusion F MindCausing HasIntellect ComposedOfMatterAndForm ComponentOf)
    (hSome : SomeBeingHasIntellect HasIntellect)
    (hMax : AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial) :
    GradeClosureFails HasIntellect AtLeastAsImmaterial := by
  sorry

/-- Near-transcription (instantiation): the etiological exclusion denies grade
closure with the same two case premises. -/
theorem gradeClosureFailsEtiological (F : Frame B α Q K E) (Selected : E → Prop)
    (HasIntellect ComposedOfMatterAndForm : B → Prop)
    (ComponentOf AtLeastAsImmaterial : B → B → Prop)
    (hExcl : EtiologicalExclusion F Selected HasIntellect ComposedOfMatterAndForm ComponentOf)
    (hSome : SomeBeingHasIntellect HasIntellect)
    (hMax : AltogetherImmaterialIsMaximallyImmaterial ComposedOfMatterAndForm ComponentOf
      AtLeastAsImmaterial) :
    GradeClosureFails HasIntellect AtLeastAsImmaterial := by
  sorry

/-! ## Finite models -/

/-- Unfold the finite models and decide. -/
local macro "room_simp" : tactic => `(tactic| simp [RoomVerdict, SpeakerUnderstands,
  UnderstandsIntrinsically, systemsModel, notesModel, roomModel, swampPowersModel,
  swampFunctionModel, clsSystems, clsRoom, profileRoom, powerSwamp, funcSwamp, humanIntellect,
  composite, componentRoom, gradeRoom, AltogetherImmaterial])

theorem chineseRoomControls : ChineseRoomControls := by
  sorry

end TruthCore.Results.Alternatives.ChineseRoom
