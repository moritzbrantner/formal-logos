module

public import TruthCore.Causality.DivineVeracityContent1410
public import TruthCore.Causality.IntentionalExemplarExtension

@[expose] public section
namespace TruthCore.Causality.DivineVeracitySelectedExistence1732

open TruthCore.Case.Catholicism
open TruthCore.Causality.NamingVeracityBatch1 (Veracity)
open TruthCore.Causality.DivineVeracityContent1410
open TruthCore.Causality.DivineVeracityContent1410.Control (σ semantics a domain)
open TruthCore.Causality.IntentionalExemplarExtension.Control
  (frame about correct sourceTakesUp)

/-- The two selected existence contents. The true bearer exists at both
worlds. The false bearer exists only at world true, the designated world. -/
def existenceContent (being : Bool) : Bool × Bool × Bool :=
  if being then (true, true, false) else (false, true, false)

/-- One independently specified legacy assertion profile. Its report is the
causal frame's actual existence condition, with no reference to assent or
to the individuated assertion profile. -/
def legacy : Veracity σ where
  Asserts g p := g = true ∧ p = frame.history.ontic.ExistsAt true false
  Believes _ _ := False
  Knows _ _ := False

/-- Both profiles assert the same existence content. Their only variation is
which content the bearer assents to. -/
def attitudes (assented : Bool × Bool × Bool) : Attitudes σ (Bool × Bool × Bool) where
  Asserts g k := g = true ∧ k = existenceContent false
  Assents g k := g = true ∧ k = assented

/-- The prior exemplar fixture supplies an apprehended, grounded output about
the distinct actual effect. In this application the output index selects the
existence content by the stipulated reading above. Its truth is checked
against the frame, separately from the prior fixture's `correct` relation. -/
def SelectedExemplar : Prop :=
    σ.IsGod true ∧ σ.HasClassicalAttributes true ∧
    frame.CausesIn true false frame.esse ∧
    ∃ k, about k false ∧ correct k false ∧ sourceTakesUp true k ∧
      existenceContent k = existenceContent false ∧
      semantics.trueAt true (existenceContent k) ∧
      ¬ semantics.trueAt false (existenceContent k)

/-- Both profiles have the actual legacy assertion, the same true asserted
content and its representation. The alternative assents to the false
countercontent in the same domain instead of the true assertion. Its failure
of accuracy uses an actual assent, and its failure of sincerity uses the
unchanged actual assertion. -/
def MatchedAssentControls : Prop :=
    SelectedExemplar ∧
    legacy.Asserts true (frame.history.ontic.ExistsAt true false) ∧
    semantics.neg (existenceContent false) = a ∧
    (∀ assented, (attitudes assented).Asserts true (existenceContent false) ∧
      AssertionRepresentation σ semantics true (attitudes assented) legacy ∧
      AssertionsInDomain σ (attitudes assented) domain ∧
      ContentAssertionTruth σ semantics true (attitudes assented)) ∧
    ContentSincere σ (attitudes (existenceContent false)) ∧
    ScopedAccuracy σ semantics true (attitudes (existenceContent false)) domain ∧
    (attitudes a).Assents true a ∧
    ¬ ContentSincere σ (attitudes a) ∧
    ¬ ScopedAccuracy σ semantics true (attitudes a) domain

end TruthCore.Causality.DivineVeracitySelectedExistence1732
