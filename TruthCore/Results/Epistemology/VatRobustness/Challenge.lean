import TruthCore.Epistemology.VatRobustness

namespace TruthCore.Results.Epistemology.VatRobustness
open TruthCore.Epistemology.VatRobustness
open TruthCore.Latin.Aquinas.SummaTheologiae (SomethingIsMovedReading)

/-- First-personal support: an arising occurrent thought, bearer-real, earlier
ability and the thought-onset premise give that something is moved (in the
proof, the thinker, in the respect of its thinking). -/
theorem movedOfOwnThought {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal OccurrentThought : R → Prop)
    (MovedIn : B → R → Prop) (subject : B)
    (hDatum : OwnThoughtAcquisition Before Present HasAt OccurrentThought subject)
    (hReal : OccurrentThoughtIsBearerReal OccurrentThought BearerReal)
    (hAble : PresentAcquisitionWasAble Before Present HasAt CanBeAt BearerReal)
    (hOnset : ThoughtOnsetIsBeingMoved Before Present HasAt CanBeAt BearerReal OccurrentThought
      MovedIn) :
    SomethingIsMovedReading MovedIn := by
  sorry

/-- Perceptual support: a perceived acquisition, veridical and bearer-real,
earlier ability and the perceived-passage premise give that something is moved
(in the proof, the perceived being, in the perceived respect). -/
theorem movedOfPerception {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop)
    (PerceivesAcquisition : B → R → Prop) (MovedIn : B → R → Prop)
    (hSees : PerceivesSomeAcquisition PerceivesAcquisition)
    (hVeridical : VeridicalAcquisitionPerception Before Present HasAt PerceivesAcquisition)
    (hReal : PerceivedRespectsAreBearerReal PerceivesAcquisition BearerReal)
    (hAble : PresentAcquisitionWasAble Before Present HasAt CanBeAt BearerReal)
    (hPassage : PerceivedPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal
      PerceivesAcquisition MovedIn) :
    SomethingIsMovedReading MovedIn := by
  sorry

/-- Strength order: the general passage premise gives its thought-onset
version. -/
theorem thoughtOnsetOfPassage {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal OccurrentThought : R → Prop)
    (MovedIn : B → R → Prop)
    (hPassage : PresentPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal MovedIn) :
    ThoughtOnsetIsBeingMoved Before Present HasAt CanBeAt BearerReal OccurrentThought MovedIn := by
  sorry

/-- Strength order: the general passage premise gives its perceived-passage
version. -/
theorem perceivedPassageOfPassage {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt CanBeAt : T → B → R → Prop) (BearerReal : R → Prop)
    (PerceivesAcquisition : B → R → Prop) (MovedIn : B → R → Prop)
    (hPassage : PresentPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal MovedIn) :
    PerceivedPassageIsBeingMoved Before Present HasAt CanBeAt BearerReal PerceivesAcquisition
      MovedIn := by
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

/-- The finite interpretations: the demon interpretation separates the two
supports, the computational vat keeps the perceptual one, each premise of the
first-personal support is needed in one interpretation, each restricted passage
premise is strictly weaker than the general one, self-motion is compatible with
the first-personal support, and a Cambridge-only change refutes the bare
variation-to-motion bridge. -/
theorem controls : Control.Certificate := by
  sorry

end TruthCore.Results.Epistemology.VatRobustness
