module

public import TruthCore.Results.Causality.RootRange.Solution
public import TruthCore.Results.Causality.SourceGrades.Solution
public import TruthCore.Results.Causality.RootIndividuation.Solution

@[expose] public section
namespace TruthCore.Results.Causality.RootRange
open TruthCore.Causality.RootRange
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt EsseCauseIsActualConcreteGround)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.MaximumCausation (graph)
open TruthCore.Causality.SourceForest (WeaklyConnected)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Causality.RootIndividuation (Basis Separates)
open TruthCore.Case.Catholicism (IsPerfect)
open TruthCore.Latin.Aquinas.SummaTheologiae

/-- Apply the source argument separately at each world, then compare
the respects realized there. No shared individual or retention rule is
assumed. The essence assignment is global. The local profile fields
used here are InAct, CausesIn and esse only. -/
theorem fromSupply {W B P R : Type} (m : Profile W B) (w : W)
    (p : W → PrimaPars.Question3.Article4.Profile B P R)
    (basis nature : B → P) (content : P → R → Prop)
    (roots : ∀ v, v = w ∨ m.ontic.frame.access w v → ActualRootExistsAt m v)
    (act : ∀ v, v = w ∨ m.ontic.frame.access w v →
      ExistingInActAt m.ontic (p v).InAct (p v).esse v)
    (ground : ∀ v, v = w ∨ m.ontic.frame.access w v →
      EsseCauseIsActualConcreteGround m v (p v).CausesIn (p v).esse)
    (compose : ∀ v, v = w ∨ m.ontic.frame.access w v → ActualEsseCauseComposes (p v))
    (connect : ∀ v, v = w ∨ m.ontic.frame.access w v → WeaklyConnected (graph (p v)))
    (join : ∀ v, v = w ∨ m.ontic.frame.access w v → LocalForksJoin (graph (p v)))
    (being : ∀ v, v = w ∨ m.ontic.frame.access w v →
      ActualityOnlyInsofarAsBeingReading (p v).InAct (p v).esse)
    (pre : ∀ v, v = w ∨ m.ontic.frame.access w v →
      PerfectionsOfEffectPreexistInCauseReading (p v).InAct (p v).CausesIn (p v).esse)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : Basis m w basis nature)
    (separate : Separates m w nature content)
    (bridge : Reflects m w p nature content) (same : SameRange m w p) :
    NecessaryActualRootAt m w := by
  have full : ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ x, ActualRoot m v x →
      IsPerfect (p v).InAct x := fun v hv x hx =>
    SourceGrades.perfectAt m v (p v) x hx (act v hv) (ground v hv)
      (compose v hv) (connect v hv) (join v hv) (being v hv) (pre v hv)
  have covers : Coverage m w p := by
    refine ⟨full w (Or.inl rfl), fun v hv => ?_⟩
    obtain ⟨y, hy⟩ := roots v (Or.inr hv)
    exact ⟨y, hy, full v (Or.inr hv) y hy⟩
  exact RootIndividuation.necessary m w basis nature content (roots w (Or.inl rfl))
    individual adapter separate (matching m w p nature content covers bridge same)

end TruthCore.Results.Causality.RootRange
