import TruthCore.Modern.Hume.CauseCarrier

namespace TruthCore.Results.Modern.Hume.CauseCarrier
open TruthCore.Modern.Hume.CauseCarrier
open TruthCore.Modern.Hume.CauseEffectAsymmetry (NoMutualCauseReading)
open TruthCore.Modal.TemporalHistory (History BeginsAt)

/-- Treatise I.3.3 §3, typed: a beginning fixes neither an originating cause of being nor
a Hume cause. On any history, the carrier with no giving and no contiguity leaves the
beginning uncaused in all three senses; when something begins strictly earlier, the
carrier with total giving, total contiguity and determination, and identity as
resemblance makes that earlier thing a cause of the beginning in all three senses. -/
theorem beginningSeparableFromCause : BeginningSeparableFromCause := by
  sorry

/-- Treatise I.3.6 §7's maxim for both typed definitions, from the priority clause on a
linear order of moments (control checked by Comparator). -/
theorem typedCauseNeverMutual {W B T R : Type} [LinearOrder T]
    (H : HumeCauseCarrier W B T R) (v : W) :
    NoMutualCauseReading (PhilosophicalCause H v) ∧ NoMutualCauseReading (NaturalCause H v) := by
  sorry

end TruthCore.Results.Modern.Hume.CauseCarrier
