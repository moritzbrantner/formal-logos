import TruthCore.Explanation.RecipientReturn
import TruthCore.Results.Explanation.RootAlternation.Coverage.Naming.Applications

namespace TruthCore.Results.Explanation.RecipientReturn

open TruthCore.Explanation.RecipientReturn
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.DirectRootSupply (EsseCauseHasPath)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic (ExcludedMiddle)

theorem necessary {W B V T R F : Type} (m : Profile W B) (w : W) (g : GradesFrame V B T R)
    (holds : W → F → Prop) (exist : B → F) (explains : W → F → F → Prop)
    (root : ActualRootExistsAt m w)
    (coh : Coherent (arenaOn m holds exist explains))
    (sound : FactiveWellFoundedAt (arenaOn m holds exist explains) w)
    (nec : ContingentExistenceNecessitatedAt (arenaOn m holds exist explains) w)
    (exercise : ContingentExistenceReasonsAreExercisesAt (arenaOn m holds exist explains)
      g.CausesIn g.esse w)
    (path : EsseCauseHasPath m w g) (em : ExcludedMiddle)
    (genus : MaximumInBeingCausesAllBeingsReading g.InAct g.MoreIn g.CausesIn g.esse)
    (existing : ExistingInActAt m.ontic g.InAct g.esse w)
    (grade : GradesToMaximumAtBeing g.InAct g.MoreIn g.esse)
    (rule : NoReverseReason m w g holds exist explains) :
    NecessaryActualRootAt m w := by
  sorry

end TruthCore.Results.Explanation.RecipientReturn
