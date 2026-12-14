module

public import TruthCore.Explanation.ProducerCapacities
public import TruthCore.Results.Explanation.ProducerTransfer.Solution
public import TruthCore.Results.Causality.NamedRootStructuralAttributes.Solution

@[expose] public section

namespace TruthCore.Results.Explanation.ProducerCapacities

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.RootWithoutLimitingPrinciple
open TruthCore.Explanation.ProducerCapacities
open TruthCore.Latin.Aquinas.SummaTheologiae

open TruthCore.Case.Catholicism
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component profile composite matterForm)
open TruthCore.Explanation.ProducerTransfer

theorem structural {W B P R : Type} (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (PriorSimply : B → B → Prop) (Composite MatterForm : B → Prop)
    (hRoot : NecessaryActualRootAt m w)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply) :
    NecessaryRootWithoutLimitingPrincipleAt m w p Composite PriorSimply := by
  obtain ⟨n, hr, hn⟩ := hRoot
  have simple : ¬ Composite n := by
    intro h
    obtain ⟨c, hne, hc⟩ := hUniting n h
    exact hr.2 c (hEsse c n hne hr.1 hc)
  refine ⟨n, hr, hn, ?_⟩
  rintro (hc | hd | ⟨y, hy, hp⟩)
  · exact simple hc
  · exact simple ((hKinds n).2 hd)
  · exact hr.2 y (hPrior y n hy hp)

private theorem immaterial (i : Bool) :
    ImmaterialIsIntellectualReading matterForm (capacity i) component ↔ i = true := by
  constructor
  · intro h
    simpa [capacity] using h .source (by unfold matterForm; decide)
      (fun _ hpart => by cases hpart.1)
  · rintro rfl x hfree hpart
    cases x with
    | source => exact Or.inl ⟨rfl, rfl⟩
    | supporter => exact (hpart .producer ⟨rfl, rfl⟩).elim
    | producer => exact (hfree rfl).elim
    | recipient => exact Or.inr rfl

private theorem appetite (i v : Bool) :
    WillFollowsIntellectReading (capacity i) (capacity v) ↔ (i = true → v = true) := by
  constructor
  · intro h hi
    simpa [capacity] using h .source (Or.inl ⟨rfl, hi⟩)
  · rintro h x (⟨hx, hi⟩ | he)
    · exact Or.inl ⟨hx, h hi⟩
    · exact Or.inr he

theorem capacities : CapacityTest := by
  obtain ⟨hb, _, hRoot, hTransfer, _⟩ := ProducerTransfer.jointTest
  obtain ⟨hInputs, hCommon, hEsse⟩ := hb true
  obtain ⟨old, _⟩ :=
    (TruthCore.Results.Causality.NecessaryClassicalGodRootControl.checks Classical.em).2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hUniting, hKinds, _, hPart, _⟩ := old
  have hPrior : SimplyPriorIsActualConcreteGround scene false prior :=
    fun _ _ _ h => ⟨trivial, Or.inl rfl, Or.inl rfl, h⟩
  have hStructural := structural scene false profile prior composite matterForm
    hRoot hEsse hUniting hKinds hPrior
  refine ⟨hInputs, hCommon, hTransfer, hRoot, hEsse, hUniting, hKinds, hPrior, hPart,
    hStructural, ?_, ?_⟩
  · rintro i ⟨r, hr⟩
    have h := (hr .supporter).mp trivial
    simp [capacity] at h
  · intro i v
    refine ⟨immaterial i, appetite i v, ?_⟩
    constructor
    · rintro ⟨x, hx, _, _, _, _, _, _, hi, hv⟩
      have eq : x = .source := by
        by_contra hne
        exact hx.2 .source ⟨trivial, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, hne⟩⟩
      subst x
      simpa [capacity] using And.intro hi hv
    · rintro ⟨hi, hv⟩
      exact TruthCore.Results.Causality.NamedRootStructuralAttributes.rootIntellectWillOfNonlimitation
        scene false profile prior component composite matterForm (capacity i) (capacity v)
        hStructural Classical.em (fun x => (hKinds x).1) hPart
        ((immaterial i).mpr hi) ((appetite i v).mpr fun _ => hv)

end TruthCore.Results.Explanation.ProducerCapacities
