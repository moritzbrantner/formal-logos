module

public import TruthCore.Results.Causality.SourceGrades.Applications
public import TruthCore.Results.Causality.CapacityModes.Solution

@[expose] public section
namespace TruthCore.Results.Causality.CapacityModes
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)


open TruthCore.Causality.CapacityModes
open TruthCore.Causality.TermSenseForks (ActFrame)
open TruthCore.Causality.DirectEsseRootPerfectionGoodness (NecessaryPerfectRootAt)

/-- Replace both psychological laws, keeping the attribution premises
separate. Any derivation of the same perfect root can supply the input. -/
theorem identify {W P R : Type} (σ : Signature)
    (m : Profile W σ.Being) (w : W)
    (p : PrimaPars.Question3.Article4.Profile σ.Being P R)
    (MoreIn : R → σ.Being → σ.Being → Prop) (PriorSimply : σ.Being → σ.Being → Prop)
    (GoodIn InPotency : σ.Being → R → Prop) (ComponentOf : σ.Being → σ.Being → Prop)
    (Composite MatterForm Infinite Eternal HasIntellect HasWill : σ.Being → Prop)
    (F : ActFrame σ.Being R) (A : Set R → Prop) (i v : R)
    (hPerfect : NecessaryPerfectRootAt m w p.InAct MoreIn p.esse)
    (hGenus : MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse)
    (hEM : ExcludedMiddle)
    (hEsse : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading p.InAct p.esse)
    (hGoodness : GoodnessIsActualityReading GoodIn p.InAct)
    (hTransfer : UniversalCauseTransfersPerfections p.InAct p.CausesIn p.esse)
    (hUniting : CompositeHasAUnitingCauseReading Composite p.CausesIn p.esse)
    (hKinds : MatterFormAndEsseEssenceAreCompositionsReading MatterForm Composite p.essenceOf p.esseOf)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hMode : Inclusive p.InAct F)
    (hExamples : Examples m w F i v HasIntellect HasWill)
    (hGain : GainVisible m w p.InAct F A)
    (hInclude : CanInclude m w p.InAct F A i v)
    (hActPrior : ActSimplyPriorToPotencyReading p.InAct InPotency PriorSimply)
    (hNotBoth : NotActAndPotencyInSameRespectReading p.InAct InPotency)
    (hInfinity : SubsistentBeingIsInfiniteReading p.essenceOf p.esseOf Infinite)
    (hEternity : ImmutableIsEternalReading InPotency Eternal)
    (hNaming : GodNamesTheFullyDescribedPrinciple p.InAct MoreIn p.CausesIn p.esse
      ComponentOf σ.IsGod)
    (hGodMaximal : GodIsMaximalInBeing σ.IsGod p.InAct MoreIn p.esse)
    (hSuffice : ClassicalAttributesSuffice σ (IsSimple Composite) (IsPerfect p.InAct)
      (IsSupremelyGood p.InAct GoodIn p.CausesIn p.esse) (IsTheOneGod σ.IsGod)
      Infinite (IsImmutable InPotency) Eternal HasIntellect HasWill) :
    NecessaryClassicalGodRootAt σ m w p
      GoodIn InPotency MoreIn PriorSimply ComponentOf
      Composite MatterForm Infinite Eternal HasIntellect HasWill ∧
    GodExists σ.IsGod := by
  have positive := derive m w p GoodIn MoreIn PriorSimply ComponentOf
    Composite MatterForm HasIntellect HasWill F A i v hPerfect hEM hGenus hEsse hBeing
    hGoodness hTransfer hUniting hKinds hPrior hNoComponent hMode hExamples hGain hInclude
  have desc := RootDescription.describe m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill positive hActPrior hNotBoth
    hInfinity hEternity
  have named := RootDescription.identify σ m w p GoodIn InPotency MoreIn PriorSimply ComponentOf
    Composite MatterForm Infinite Eternal HasIntellect HasWill desc hEM hGenus hEsse
    hNaming hGodMaximal hSuffice
  exact ⟨named, NecessaryClassicalGodRootGodExists.godExists σ m w p GoodIn InPotency
    MoreIn PriorSimply ComponentOf Composite MatterForm Infinite Eternal HasIntellect
    HasWill named⟩


namespace Example
open Control Control.Kind
open TruthCore.Causality.SourceGrades.Control (world)
open SourceGrades.Example (derived parts extra eternal)

def p : PrimaPars.Question3.Article4.Profile Nat Nat Kind where
  InAct := act
  CausesIn := cause
  esse := esse
  essenceOf := fun _ => 0
  esseOf := id
  essentialPrinciplesAloneSufficeForEsse := fun _ => False

def above (r : Kind) (c x : Nat) := r = esse ∧ c = 0 ∧ x ≠ 0
def prior (c x : Nat) := cause c x esse
def potency (_ : Nat) (_ : Kind) : Prop := False

/-- The extension of the name is fixed, even in the negative controls. -/
def named (i v : Prop) : Signature :=
  { SourceGrades.Example.named with
    HasClassicalAttributes := NineClassicalAttributes (IsSimple derived) (IsPerfect act)
      (IsSupremelyGood act act cause esse) (IsTheOneGod extra)
      extra (IsImmutable potency) eternal (capacity i) (capacity v) }

theorem perfect : NecessaryPerfectRootAt world () act above esse := by
  refine ⟨0, tests.1, fun _ _ => trivial, ?_, ⟨Or.inl rfl, fun _ h => h.2.2 rfl⟩,
    tests.2.1⟩
  intro x hx
  exact Classical.byContradiction fun ne => hx.2 0 ⟨trivial, trivial, rfl, rfl, ne⟩

/-- Even where the bare name always has a referent, the stronger
conclusion about that referent distinguishes the four interpretations. -/
theorem application (i v : Prop) :
    GodExists (named i v).IsGod ∧
    (NecessaryClassicalGodRootAt (named i v) world () p act potency above prior parts
      derived derived extra eternal (capacity i) (capacity v) ↔ i ∧ v) := by
  refine ⟨⟨(0 : Nat), rfl⟩, ?_, ?_⟩
  · rintro ⟨x, _, _, _, _, _, hx, ⟨_, _, _, _, _, _, _, hi, hv⟩, _⟩
    exact ⟨hi.resolve_left (fun ne => ne hx), hv.resolve_left (fun ne => ne hx)⟩
  · intro both
    have maximum : IsMaximumIn act above esse 0 :=
      ⟨Or.inl rfl, fun _ h => h.2.2 rfl⟩
    have grounded : SimplyPriorIsActualConcreteGround world () prior :=
      fun _ _ _ h => ⟨trivial, trivial, rfl, h.1, h.2.1⟩
    obtain ⟨mode, examples, feasible, visibility⟩ := tests.2.2.2.2.1 i v
    refine (identify (named i v) world () p above prior act potency parts
      derived derived extra eternal (capacity i) (capacity v)
      (modes i v) freely understanding choice perfect ?_ Classical.em
      (fun c x ne _ => grounded c x ne) (fun _ _ _ => Or.inr (show given esse from fun h => Kind.noConfusion h))
      (fun _ _ => Iff.rfl) tests.2.2.1
      (fun _ h => ⟨(0 : Nat), Ne.symm h, rfl, h, show given esse from fun h => Kind.noConfusion h⟩)
      (fun _ => ⟨id, fun h eq => h eq⟩) grounded (fun _ _ h => h.elim)
      mode examples (visibility.mpr both) feasible
      (fun _ _ h => h.elim) (fun _ _ h => h.2) (fun _ h => h) (fun _ _ => trivial)
      (fun _ _ _ _ _ hu => (hu (0 : Nat) maximum).symm)
      (fun x h => (show (0 : Nat) = x from Eq.symm h) ▸ maximum)
      (fun _ a b c d e f g h j => ⟨a, b, c, d, e, f, g, h, j⟩)).1
    intro x h y ne _
    have eq : x = (0 : Nat) := Classical.byContradiction fun nx => h.2 (0 : Nat) ⟨rfl, rfl, nx⟩
    exact ⟨eq, eq ▸ ne, show given esse from fun h => Kind.noConfusion h⟩

end Example
end TruthCore.Results.Causality.CapacityModes
