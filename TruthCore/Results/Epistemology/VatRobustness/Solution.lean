module

public import TruthCore.Epistemology.VatRobustness

@[expose] public section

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
    SomethingIsMovedReading MovedIn :=
  let ⟨r, hThought, t, t', hPt, hPt', hBefore, hNot, hHas⟩ := hDatum
  have hR : BearerReal r := hReal r hThought
  ⟨subject, r, hPassage subject r t t' hPt hPt' hBefore hR
    (hAble subject r t t' hPt hPt' hBefore hR hNot hHas) hNot hHas⟩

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
    SomethingIsMovedReading MovedIn :=
  let ⟨b, r, hb⟩ := hSees
  let ⟨t, t', hPt, hPt', hBefore, hNot, hHas⟩ := hVeridical b r hb
  have hR : BearerReal r := hReal b r hb
  ⟨b, r, hPassage b r t t' hPt hPt' hBefore hR
    (hAble b r t t' hPt hPt' hBefore hR hNot hHas) hNot hHas⟩

/-- From variation to acquisition: if the subject's thinking varies within the
present and every cessation of a thought respect there has an onset, some
thought respect is acquired within the present. -/
theorem ownThoughtAcquisitionOfVariation {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (OccurrentThought : R → Prop) (subject : B)
    (hVaries : OwnThoughtVariation Before Present HasAt OccurrentThought subject)
    (hOnset : ThoughtCessationHasOnset Before Present HasAt OccurrentThought subject) :
    OwnThoughtAcquisition Before Present HasAt OccurrentThought subject :=
  let ⟨r, hThought, t, t', hPt, hPt', hBefore, hChange⟩ := hVaries
  match hChange with
  | Or.inl ⟨hNot, hHas⟩ => ⟨r, hThought, t, t', hPt, hPt', hBefore, hNot, hHas⟩
  | Or.inr ⟨hHas, hNot⟩ =>
    let ⟨r', hThought', hNot', hHas'⟩ :=
      hOnset r t t' hPt hPt' hBefore hThought hHas hNot
    ⟨r', hThought', t, t', hPt, hPt', hBefore, hNot', hHas'⟩

/-- Strength order: an arising thought is a variation of thinking. -/
theorem ownThoughtVariationOfAcquisition {B R T : Type} (Before : T → T → Prop) (Present : T → Prop)
    (HasAt : T → B → R → Prop) (OccurrentThought : R → Prop) (subject : B)
    (hAcquires : OwnThoughtAcquisition Before Present HasAt OccurrentThought subject) :
    OwnThoughtVariation Before Present HasAt OccurrentThought subject :=
  let ⟨r, hThought, t, t', hPt, hPt', hBefore, hNot, hHas⟩ := hAcquires
  ⟨r, hThought, t, t', hPt, hPt', hBefore, Or.inl ⟨hNot, hHas⟩⟩

/-- The re-presentation probes: every support bundle is recoverable from the
floor content once its parameters are chosen freely. -/
theorem probes : ReinterpretationProbes := by
  refine ⟨?_, ?_, ?_⟩
  · intro B R T Before Present MovedIn ⟨t₀, t₁, hP₀, hP₁, hB, hNe⟩
    constructor
    · intro ⟨x, r, hm⟩
      refine ⟨fun t y s => t = t₁ ∧ y = x ∧ s = r, fun _ _ _ => True, fun _ => True,
        ⟨x, r, trivial, t₀, t₁, hP₀, hP₁, hB, fun h => hNe h.1, rfl, rfl, rfl⟩,
        fun _ _ _ _ _ _ _ _ _ _ => trivial, ?_⟩
      intro y s _ _ _ _ _ _ _ _ hHas
      obtain ⟨_, rfl, rfl⟩ := hHas
      exact hm
    · intro ⟨HasAt, CanBeAt, BearerReal, ⟨x, r, hR, t, t', hPt, hPt', hBefore, hNot, hHas⟩,
        hAble, hPassage⟩
      exact ⟨x, r, hPassage x r t t' hPt hPt' hBefore hR
        (hAble x r t t' hPt hPt' hBefore hR hNot hHas) hNot hHas⟩
  · intro B R T Before Present MovedIn ⟨t₀, t₁, hP₀, hP₁, hB, hNe⟩ ⟨x, r, hm⟩
    refine ⟨fun t y s => t = t₁ ∧ y = x ∧ s = r, fun _ _ _ => True, fun _ => True,
      fun s => s = r, x, ⟨r, rfl, t₀, t₁, hP₀, hP₁, hB, fun h => hNe h.1, rfl, rfl, rfl⟩,
      fun _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial, ?_⟩
    intro y s _ _ _ _ _ _ _ _ hHas
    obtain ⟨_, rfl, rfl⟩ := hHas
    exact hm
  · intro B R T Before Present MovedIn ⟨t₀, t₁, hP₀, hP₁, hB, hNe⟩ ⟨x, r, hm⟩
    refine ⟨fun t y s => t = t₁ ∧ y = x ∧ s = r, fun _ _ _ => True, fun _ => True,
      fun y s => y = x ∧ s = r, ⟨x, r, rfl, rfl⟩, ?_, fun _ _ _ => trivial,
      fun _ _ _ _ _ _ _ _ _ _ => trivial, ?_⟩
    · intro y s hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨t₀, t₁, hP₀, hP₁, hB, fun h => hNe h.1, rfl, rfl, rfl⟩
    · intro y s _ _ _ _ _ _ _ _ hHas
      obtain ⟨_, rfl, rfl⟩ := hHas
      exact hm

namespace Control
open TruthCore.Epistemology.VatRobustness.Control

private theorem arises_false_false : ¬ thoughtArises false false false :=
  fun h => Bool.noConfusion h.1

private theorem arises_true_false : thoughtArises true false false := ⟨rfl, rfl, rfl⟩

/-- In `thoughtArises`, any present acquisition is the subject's acquisition of
the thought respect. -/
private theorem arises_only {x r t' : Bool} (h : thoughtArises t' x r) :
    x = false ∧ r = false := ⟨h.2.1, h.2.2⟩

private theorem disembodied : DisembodiedThinker := by
  refine ⟨⟨true, true, rfl, rfl⟩, ?_, ⟨false, rfl, false, true, trivial, trivial,
    ⟨rfl, rfl⟩, arises_false_false, arises_true_false⟩, fun _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ _ => trivial, ?_, ⟨false, false, rfl, rfl⟩, ?_⟩
  · intro h
    obtain ⟨_, _, _, _, _, _, hHas⟩ := h true true ⟨rfl, rfl⟩
    exact Bool.noConfusion hHas.2.1
  · intro x r _ t' _ _ _ _ _ _ hHas
    exact arises_only (t' := t') hHas
  · intro r h
    exact Bool.noConfusion h.1

private theorem static_ : StaticMind := by
  refine ⟨⟨true, true, rfl, rfl⟩, ?_, ?_, fun _ _ => trivial,
    fun _ _ _ _ _ _ _ _ hNot hHas => absurd hHas hNot, ?_, fun ⟨_, _, h⟩ => h⟩
  · intro h
    obtain ⟨_, _, _, _, _, _, hHas⟩ := h true true ⟨rfl, rfl⟩
    exact Bool.noConfusion hHas.1
  · intro ⟨_, _, _, _, _, _, _, hNot, hHas⟩
    exact hNot hHas
  · intro _ _ _ _ _ _ _ _ _ hNot hHas
    exact absurd hHas hNot

private theorem atAt : AtAtPassage := by
  refine ⟨⟨false, rfl, false, true, trivial, trivial, ⟨rfl, rfl⟩, arises_false_false,
    arises_true_false⟩, fun _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial, ?_,
    ⟨false, false, false, true, trivial, trivial, ⟨rfl, rfl⟩, trivial, trivial,
      arises_false_false, arises_true_false, fun h => h⟩, fun ⟨_, _, h⟩ => h⟩
  intro h
  exact h false false false true trivial trivial ⟨rfl, rfl⟩ trivial trivial
    arises_false_false arises_true_false

private theorem megarian : MegarianAbility := by
  refine ⟨⟨false, rfl, false, true, trivial, trivial, ⟨rfl, rfl⟩, arises_false_false,
    arises_true_false⟩, fun _ _ => trivial, ?_, ?_, fun ⟨_, _, h⟩ => h⟩
  · intro h
    exact arises_false_false (h false false false true trivial trivial ⟨rfl, rfl⟩ trivial
      arises_false_false arises_true_false)
  · intro _ _ _ _ _ _ _ _ hAble hNot _
    exact absurd hAble hNot

private theorem cambridge : CambridgeThought := by
  refine ⟨⟨false, rfl, false, true, trivial, trivial, ⟨rfl, rfl⟩, arises_false_false,
    arises_true_false⟩, fun h => h false rfl, fun _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ _ h => h.elim, fun ⟨_, _, h⟩ => h⟩

private theorem ceases_true {x r : Bool} : ¬ thoughtCeases true x r :=
  fun h => Bool.noConfusion h.1

private theorem cessation : CessationOnly := by
  refine ⟨⟨false, rfl, false, true, trivial, trivial, ⟨rfl, rfl⟩,
    Or.inr ⟨⟨rfl, rfl, rfl⟩, ceases_true⟩⟩, ?_, ?_, fun _ _ => trivial, ?_, ?_,
    fun ⟨_, _, h⟩ => h⟩
  · intro ⟨_, _, t, t', _, _, hB, _, hHas⟩
    obtain ⟨_, rfl⟩ := hB
    exact ceases_true hHas
  · intro h
    obtain ⟨_, _, _, hHas⟩ :=
      h false false true trivial trivial ⟨rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ ceases_true
    exact ceases_true hHas
  · intro _ _ _ t' _ _ hB _ _ hHas
    obtain ⟨_, rfl⟩ := hB
    exact absurd hHas ceases_true
  · intro _ _ _ t' _ _ hB _ _ _ hHas
    obtain ⟨_, rfl⟩ := hB
    exact absurd hHas ceases_true

end Control

/-- The finite interpretations: perception fails in the disembodied
interpretation while the first-personal support goes through, and each premise
of that support is needed in one interpretation. -/
theorem controls : Control.Certificate :=
  ⟨Control.disembodied, Control.static_, Control.atAt, Control.megarian,
    Control.cambridge, Control.cessation⟩

end TruthCore.Results.Epistemology.VatRobustness
