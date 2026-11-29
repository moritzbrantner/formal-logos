module

public import TruthCore.Modern.Hume.CauseCarrier

@[expose] public section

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
  intro W B T R _ h esse v x t hx
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨h, fun _ _ _ _ => False, fun _ _ _ => False, fun _ _ _ => False,
      fun _ _ => False, fun _ _ => False, esse⟩,
      fun _ _ _ => False, fun _ _ => False, fun _ _ => False⟩, rfl, ?_, ?_, ?_⟩
    · rintro ⟨c, b, _, hg⟩
      exact hg
    · rintro ⟨a, _, hc, _⟩
      exact hc
    · rintro ⟨a, _, hc, _⟩
      exact hc
  · rintro ⟨a, s, hst, ha⟩
    let H : HumeCauseCarrier W B T R :=
      ⟨⟨h, fun _ _ _ _ => True, fun _ _ _ => False, fun _ _ _ => False,
        fun _ _ => False, fun _ _ => False, esse⟩,
        fun _ _ _ => True, fun a a' => a = a', fun _ _ => True⟩
    have hprec : Precedes H v a x := ⟨s, t, hst, ha, hx⟩
    refine ⟨H, rfl, a, ⟨t, hx, trivial⟩, ⟨hprec, trivial, ?_⟩, ⟨hprec, trivial, trivial⟩⟩
    intro a' ha'
    subst ha'
    exact ⟨x, rfl, hprec, trivial⟩

/-- Treatise I.3.6 §7's maxim for both typed definitions, from the priority clause on a
linear order of moments (control checked by Comparator). -/
theorem typedCauseNeverMutual {W B T R : Type} [LinearOrder T]
    (H : HumeCauseCarrier W B T R) (v : W) :
    NoMutualCauseReading (PhilosophicalCause H v) ∧ NoMutualCauseReading (NaturalCause H v) :=
  ⟨philosophicalCause_noMutual H v, naturalCause_noMutual H v⟩

end TruthCore.Results.Modern.Hume.CauseCarrier
