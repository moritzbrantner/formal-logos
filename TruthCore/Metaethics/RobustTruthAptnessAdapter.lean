module

public import TruthCore.Metaethics.ErrorSenses

/-!
# Robust-aptness readings at the TRUTH_APT_4 declaration (#2246)

The sense TRUTH_APT_4 (robust truth-aptness) is declared as the primitive field
`RobustTruthAptness.RobustlyTruthApt` (`TruthCore.Metaethics.ErrorSenses`). The
readings that use robust aptness take a bare predicate `RobustlyTruthApt :
Sentence → Prop` instead, so no statement type reached the sense declaration and
`bind-check` could not see the sense.

This adapter, in the style of `TruthCore.Causality.FrameAdapters` (#1784), connects
the two without editing any reading or frozen Challenge:

* `frameOf P` packages a bare predicate as a `RobustTruthAptness` frame, and
  `frameOf_eta` shows that every frame is `frameOf` of its own field;
* for each reading, `…_iff_frame` states that the reading at a bare predicate `P`
  is, by definition (`Iff.rfl`), the reading at `(frameOf P).RobustlyTruthApt`.

A result that instantiates a reading at `R.RobustlyTruthApt` for a frame
`R : RobustTruthAptness Sentence` therefore has a type that reaches the sense
declaration, and binds to the existing statement records of the reading, whose
Lean declarations are the readings' own heads. Existing results stay as they are;
the equivalences say that each of them, taken at `P`, is the same proposition at
the frame `frameOf P`.

Nothing here adds content: whether a sentence is robustly truth-apt stays the
primitive the definition record of TRUTH_APT_4 describes.
-/

@[expose] public section

namespace TruthCore.Metaethics.RobustTruthAptnessAdapter

open TruthCore.Metaethics
open TruthCore.English.VanRoojen

universe u v

/-- The TRUTH_APT_4 frame whose robust-aptness field is the predicate `P`. -/
def frameOf {Sentence : Sort v} (P : Sentence → Prop) : RobustTruthAptness Sentence :=
  ⟨P⟩

theorem frameOf_robustlyTruthApt {Sentence : Sort v} (P : Sentence → Prop) :
    (frameOf P).RobustlyTruthApt = P :=
  rfl

/-- Every TRUTH_APT_4 frame is the frame of its own field. -/
theorem frameOf_eta {Sentence : Sort v} (R : RobustTruthAptness Sentence) :
    frameOf R.RobustlyTruthApt = R :=
  rfl

/-! ## The readings in `TruthCore.Metaethics` -/

theorem noRobustMoralError_iff_frame {Agent : Sort u} {Sentence : Sort v}
    (Accepts : Agent → Sentence → Prop) (Moral P Holds : Sentence → Prop) :
    NoRobustMoralError Accepts Moral P Holds ↔
      NoRobustMoralError Accepts Moral (frameOf P).RobustlyTruthApt Holds :=
  Iff.rfl

theorem noRobustGenuineMoralContradiction_iff_frame {Agent : Sort u} {Sentence : Sort v}
    (Accepts Rejects : Agent → Sentence → Prop) (Moral P : Sentence → Prop) :
    NoRobustGenuineMoralContradiction Accepts Rejects Moral P ↔
      NoRobustGenuineMoralContradiction Accepts Rejects Moral (frameOf P).RobustlyTruthApt :=
  Iff.rfl

theorem robustAptnessIsAptitude_iff_frame {Sentence : Sort v} (P TruthApt : Sentence → Prop) :
    RobustAptnessIsAptitude P TruthApt ↔
      RobustAptnessIsAptitude (frameOf P).RobustlyTruthApt TruthApt :=
  Iff.rfl

theorem noMoralSentenceRobustlyTruthApt_iff_frame {Sentence : Sort v}
    (Moral P : Sentence → Prop) :
    NoMoralSentenceRobustlyTruthApt Moral P ↔
      NoMoralSentenceRobustlyTruthApt Moral (frameOf P).RobustlyTruthApt :=
  Iff.rfl

theorem noMoralSentenceTruthAptInAnySense_iff_frame {Sentence : Sort v}
    (Moral P MinimalTruthApt : Sentence → Prop) :
    NoMoralSentenceTruthAptInAnySense Moral P MinimalTruthApt ↔
      NoMoralSentenceTruthAptInAnySense Moral (frameOf P).RobustlyTruthApt MinimalTruthApt :=
  Iff.rfl

/-! ## The van Roojen readings -/

theorem quasiRealistMinimalTruthAptReading_iff_frame {Sentence : Sort v}
    (Moral TruthApt P : Sentence → Prop) :
    QuasiRealistMinimalTruthAptReading Moral TruthApt P ↔
      QuasiRealistMinimalTruthAptReading Moral TruthApt (frameOf P).RobustlyTruthApt :=
  Iff.rfl

theorem realistRobustTruthAptReading_iff_frame {Sentence : Sort v} (Moral P : Sentence → Prop) :
    RealistRobustTruthAptReading Moral P ↔
      RealistRobustTruthAptReading Moral (frameOf P).RobustlyTruthApt :=
  Iff.rfl

theorem noRobustTruthAptnessBeyondMinimalReading_iff_frame {Sentence : Sort v}
    (TruthApt P : Sentence → Prop) :
    NoRobustTruthAptnessBeyondMinimalReading TruthApt P ↔
      NoRobustTruthAptnessBeyondMinimalReading TruthApt (frameOf P).RobustlyTruthApt :=
  Iff.rfl

theorem robustMoralTruthSuitedToExplainReading_iff_frame {Sentence : Sort v}
    (Moral P SuitedToExplainTalk : Sentence → Prop) :
    RobustMoralTruthSuitedToExplainReading Moral P SuitedToExplainTalk ↔
      RobustMoralTruthSuitedToExplainReading Moral (frameOf P).RobustlyTruthApt
        SuitedToExplainTalk :=
  Iff.rfl

end TruthCore.Metaethics.RobustTruthAptnessAdapter
