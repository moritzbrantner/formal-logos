module

public import TruthCore.Results.Causality.DirectRootSupply.Solution
public import TruthCore.Results.Causality.ActualCommonRoot.Solution
public import TruthCore.Results.Causality.ActualAncestralSource.Solution
public import TruthCore.Results.Causality.RootSupplyInterface.Solution

@[expose] public section
namespace TruthCore.Results.Explanation.RootAlternation.Coverage

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.ConcreteRootAccess (UniversalRootAccess RootAccess)
open TruthCore.Causality.ActualAncestralSource (CommonActualGroundingAncestry)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.DirectRootSupply (paths EsseCauseHasPath)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results.Causality

/-- A cause in the selected respect gives a direct edge only in the
profile whose ground relation already records positive paths. -/
theorem onPaths {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (h : EsseCauseHasPath m w G) :
    EsseCauseIsActualConcreteGround (paths m) w G.CausesIn G.esse := by
  intro c x ne hx hc
  have path := h c x ne hx hc
  have src := ThinkingRootFork.actualOfPositiveGroundPath m w path
  exact ⟨src.1, src.2, path⟩

theorem reach {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (root : ActualRootExistsAt m w) (em : ExcludedMiddle)
    (genus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (existing : ExistingInActAt m.ontic G.InAct G.esse w)
    (esse : EsseCauseHasPath m w G)
    (grades : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse) :
    CommonActualGroundingAncestry m w := by
  obtain ⟨n, hn⟩ := root
  have pathRoot := (DirectRootSupply.rootIff m w n).mpr hn
  have common := ActualCommonRoot.commonRoot (paths m) w G.InAct G.MoreIn G.CausesIn G.esse
    ⟨n, hn.1⟩ (RootSupplyInterface.wholeRosterOfActualRootExists (paths m) w ⟨n, pathRoot⟩)
    em genus existing (onPaths m w G esse) grades
  apply ActualAncestralSource.groundingAncestryOfUniqueAndAccess m w
  · obtain ⟨r, hr, u⟩ := ActualCommonRoot.uniqueRoot _ _ common
    exact ⟨r, (DirectRootSupply.rootIff m w r).mp hr,
      fun x hx => u x ((DirectRootSupply.rootIff m w x).mpr hx)⟩
  · obtain ⟨r, hr, cover⟩ := common
    have start : RootAccess m w r := .root ((DirectRootSupply.rootIff m w r).mp hr)
    have walk {x : B} (p : Relation.TransGen (ActualConcreteGround m w) r x) :
        ActualConcrete m w x → RootAccess m w x := by
      induction p with
      | single e => exact fun hx => .step start hx e
      | tail _ e ih => exact fun hx => .step (ih ⟨e.1,e.2.1⟩) hx e
    intro x hx
    rcases cover x hx with eq | e
    · exact eq.symm ▸ start
    · exact walk e.2.2 hx

end TruthCore.Results.Explanation.RootAlternation.Coverage
