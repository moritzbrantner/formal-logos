import TruthCore.Explanation.ProducerRoot
import TruthCore.Results.Causality.GradesAtBeingRoutes.Solution
import TruthCore.Results.Explanation.AbstractValueFoundation.Solution

namespace TruthCore.Results.Explanation.ProducerRoot

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.NecessaryRootUniqueness
open TruthCore.Causality.NecessaryConcreteUnderived
open TruthCore.Causality.NecessarySupportCoverage
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.Round2Grounding (EsseCausesAreConcrete)
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- Descend among existence facts to an actual concrete root necessary at w. -/
theorem actualRoot {W B R F : Type} (m : Profile W B) (holds : W → F → Prop)
    (exist : B → F) (explains : W → F → F → Prop) (CausesIn : B → B → R → Prop) (esse : R)
    (w : W) (hCoh : Coherent (arenaOn m holds exist explains))
    (hSound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (hNec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (hEx : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      CausesIn esse w)
    (hConc : EsseCausesAreConcrete m CausesIn esse)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains) :
    NecessaryActualRootAt m w := by
  sorry

/-- Restrict both the grades and genus assumptions to esse. -/
theorem uniqueRoot {W B R : Type} (m : Profile W B) (w : W)
    (InAct : B → R → Prop) (MoreIn : R → B → B → Prop)
    (CausesIn : B → B → R → Prop) (esse : R)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hGenus : MaximumInBeingCausesAllBeingsReading InAct MoreIn CausesIn esse)
    (hExisting : ExistingInActAt m.ontic InAct esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w CausesIn esse)
    (hApproach : GradesToMaximumAtBeing InAct MoreIn esse) :
    UniqueNecessaryActualRootAt m w := by
  sorry

/-- Coverage extends the exclusion of existing concrete grounds to every world. -/
theorem underived {W B : Type} (m : Profile W B) (w : W)
    (hRoot : NecessaryActualRootAt m w) (hCov : NecessarySupportActuallyCovered m w) :
    NecessaryConcreteUnderivedAt m w := by
  sorry

/-- The selected necessary root supplies the witness for the open naming rule. -/
theorem godExists {W B R : Type} (m : Profile W B) (w : W)
    (InAct : B → R → Prop) (MoreIn : R → B → B → Prop)
    (CausesIn : B → B → R → Prop) (esse : R)
    (PriorSimply ComponentOf : B → B → Prop) (IsGod : B → Prop)
    (hRoot : NecessaryActualRootAt m w) (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hGenus : MaximumInBeingCausesAllBeingsReading InAct MoreIn CausesIn esse)
    (hExisting : ExistingInActAt m.ontic InAct esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w CausesIn esse)
    (hApproach : GradesToMaximumAtBeing InAct MoreIn esse)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hTransfer : UniversalCauseTransfersPerfections InAct CausesIn esse)
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf IsGod) :
    GodExists IsGod := by
  sorry

/-- A contingent supporter is compatible with the path premise.
Removing a single correspondence requirement can leave no necessary root. -/
theorem pathControls : PathControls := by
  sorry

end TruthCore.Results.Explanation.ProducerRoot
