module

public import TruthCore.Results.Explanation.RootAlternation.Coverage.Solution
public import TruthCore.Results.Causality.DirectRootSupply.Solution
public import TruthCore.Results.Causality.PerfectRootIntellectFromGovernor.Solution

@[expose] public section
namespace TruthCore.Results.Explanation.RootAlternation.Coverage.Naming
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Results.Causality
open TruthCore.Causality.DirectRootSupply
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.CompactSuppliers (NecessarySupply)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

theorem maximum {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (n : B) (hr : ActualRoot m w n) (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse) :
    IsMaximumIn G.InAct G.MoreIn G.esse n ∧
    ∀ x, IsMaximumIn G.InAct G.MoreIn G.esse x → x = n := by
  have ident := PerfectRootIntellectFromGovernor.maximumEqualsActualRootAtBeing
    (paths m) w G.InAct G.MoreIn G.CausesIn G.esse n ((DirectRootSupply.rootIff m w n).mpr hr)
    (hExisting n hr.1.2) hEM hGenus (onPaths m w G hEsse)
  obtain ⟨x, hx⟩ := GradesAtBeingRoutes.maximumExistsOfExistingRootAtBeing
    m w G.InAct G.MoreIn G.esse n hr hExisting hApproach hEM
  have top : IsMaximumIn G.InAct G.MoreIn G.esse n := ident x hx ▸ hx
  exact ⟨top, ident⟩

/-- Identify the supplied root itself. No modal qualification enters the description. -/
theorem named {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (n : B) (hr : ActualRoot m w n) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    IsGod n := by
  have first : IsFirstBeing G.PriorSimply n := by
    intro y hy
    exact (hEM (y=n)).resolve_right fun ne => hr.2 y (hPrior y n ne hy)
  obtain ⟨top, ident⟩ := maximum m w G n hr hEM hGenus hExisting hEsse hApproach
  have firstMax : MaximumInBeingIsFirstBeing G.InAct G.MoreIn G.esse G.PriorSimply := by
    intro z hz
    exact (ident z hz).symm ▸ first
  exact TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer.reducedDescription
    G.InAct G.MoreIn G.CausesIn G.esse ComponentOf G.PriorSimply IsGod
    hBeing hTransfer hNoComponent firstMax hFull n top (hGenus n top) ident

theorem godExists {W B V T R : Type} (m : Profile W B) (w : W) (G : GradesFrame V B T R)
    (ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : ActualRootExistsAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w G.PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading G.InAct G.MoreIn G.CausesIn G.esse)
    (hExisting : ExistingInActAt m.ontic G.InAct G.esse w)
    (hEsse : EsseCauseHasPath m w G)
    (hApproach : GradesToMaximumAtBeing G.InAct G.MoreIn G.esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading G.InAct G.esse)
    (hTransfer : UniversalCauseTransfersPerfections G.InAct G.CausesIn G.esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf G.PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn G.CausesIn G.esse
      ComponentOf IsGod) :
    GodExists IsGod := by
  obtain ⟨n, hr⟩ := hRoot
  exact ⟨n, named m w G ComponentOf IsGod n hr hEM hPrior hGenus hExisting hEsse
    hApproach hBeing hTransfer hNoComponent hFull⟩

end TruthCore.Results.Explanation.RootAlternation.Coverage.Naming
