import TruthCore.Epistemology.VatRobustness

namespace TruthCore.Results.Epistemology.VatRobustness
open TruthCore.Epistemology.VatRobustness
open TruthCore.Latin.Aquinas.SummaTheologiae (SomethingIsMovedReading)

/-- First-personal support: an arising occurrent thought, bearer-real, together
with the two transfer premises, gives that something is moved (in the proof, the thinker, in
the respect of its thinking). -/
theorem movedOfOwnThought {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal OccurrentThought : R → Prop)
    (MovedIn : B → R → Prop) (subject : B)
    (hDatum : OwnThoughtAcquisition Before Present HasAt OccurrentThought subject)
    (hReal : OccurrentThoughtIsBearerReal OccurrentThought BearerReal)
    (hAble : PresentAcquisitionWasAble Before Present HasAt CanBeAt BearerReal)
    (hPassage : PresentPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal MovedIn) :
    SomethingIsMovedReading MovedIn := by
  sorry

/-- Perceptual support: a perceived acquisition, veridical and bearer-real,
together with the same two transfer premises, gives that something is moved
(in the proof, the perceived being, in the perceived respect). -/
theorem movedOfPerception {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop)
    (PerceivesAcquisition : B → R → Prop) (MovedIn : B → R → Prop)
    (hSees : PerceivesSomeAcquisition PerceivesAcquisition)
    (hVeridical : VeridicalAcquisitionPerception Before Present HasAt PerceivesAcquisition)
    (hReal : PerceivedRespectsAreBearerReal PerceivesAcquisition BearerReal)
    (hAble : PresentAcquisitionWasAble Before Present HasAt CanBeAt BearerReal)
    (hPassage : PresentPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal MovedIn) :
    SomethingIsMovedReading MovedIn := by
  sorry

/-- From variation to acquisition: if the subject's thinking varies within the
present and every cessation of a thought respect there has an onset, some
thought respect is acquired within the present. -/
theorem ownThoughtAcquisitionOfVariation {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (OccurrentThought : R → Prop) (subject : B)
    (hVaries : OwnThoughtVariation Before Present HasAt OccurrentThought subject)
    (hOnset : ThoughtCessationHasOnset Before Present HasAt OccurrentThought subject) :
    OwnThoughtAcquisition Before Present HasAt OccurrentThought subject := by
  sorry

/-- Strength order: an arising thought is a variation of thinking. -/
theorem ownThoughtVariationOfAcquisition {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (OccurrentThought : R → Prop) (subject : B)
    (hAcquires : OwnThoughtAcquisition Before Present HasAt OccurrentThought subject) :
    OwnThoughtVariation Before Present HasAt OccurrentThought subject := by
  sorry

/-- The re-presentation probes: every support bundle is recoverable from the
floor content once its parameters are chosen freely. -/
theorem probes : ReinterpretationProbes := by
  sorry

namespace Control
open TruthCore.Epistemology.VatRobustness.Control

end Control

/-- The finite interpretations: perception fails in the disembodied
interpretation while the first-personal support goes through, and each premise
of that support is needed in one interpretation. -/
theorem controls : Control.Certificate := by
  sorry

end TruthCore.Results.Epistemology.VatRobustness
