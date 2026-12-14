module

public import TruthCore.Results.Explanation.LocalDescent.Solution
public import TruthCore.Results.Causality.NamedNecessity.Solution
public import TruthCore.Results.Causality.PerfectionReturn.Solution
public import TruthCore.Results.Explanation.ProducerTransfer.Solution

@[expose] public section

namespace TruthCore.Results.Causality.NamedNecessity
open TruthCore.Explanation.LocalDescent (LocalDescentAt)
open TruthCore.Modal.ModalOntologicalCase (NecessaryGodConcreteAt)

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ExistenceActuality
open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Logic (ExcludedMiddle)

open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.UniversalPreexistence (UniversalSourcePreexistence)
open TruthCore.Causality.PerfectionReturn (NoReturn)
open TruthCore.Explanation.ExistenceAncestry (ContingentExistenceHasAncestor)

/-- Local descent identifies a necessary root before the grade and naming
steps. Preserve that very witness, without first assuming GodExists,
GodReachesActualConcreta or EveryContingentGroundedAt. -/
theorem viaLocalDescent {W R F : Type} (σ : Signature) (m : Profile W σ.Being) (w : W)
    (holds : W → F → Prop) (exist : σ.Being → F) (explains : W → F → F → Prop)
    (InAct : σ.Being → R → Prop) (MoreIn : R → σ.Being → σ.Being → Prop)
    (CausesIn : σ.Being → σ.Being → R → Prop) (esse : R)
    (PriorSimply ComponentOf : σ.Being → σ.Being → Prop)
    (hCoh : Coherent (arenaOn m holds exist explains))
    (hLocal : LocalDescentAt (arenaOn m holds exist explains) w)
    (hEarlier : ContingentExistenceHasAncestor m holds exist explains w)
    (hSome : SomeContingentExistenceAt (arenaOn m holds exist explains) w)
    (hPath : NecessarySupportHasReasonPath m w exist explains)
    (hEM : ExcludedMiddle)
    (hPrior : SimplyPriorIsActualConcreteGround m w PriorSimply)
    (hGenus : MaximumInGenusCausesAllInGenusReading InAct MoreIn CausesIn)
    (hExisting : ExistingInActAt m.ontic InAct esse w)
    (hEsse : EsseCauseIsActualConcreteGround m w CausesIn esse)
    (hGrades : GradesByApproachToAMaximumReading InAct MoreIn)
    (hBeing : ActualityOnlyInsofarAsBeingReading InAct esse)
    (hPre : UniversalSourcePreexistence (gradesOf InAct MoreIn CausesIn esse))
    (hNo : NoReturn (gradesOf InAct MoreIn CausesIn esse))
    (hNoComponent : NoComponentIsFirstBeingReading ComponentOf PriorSimply)
    (hFull : GodNamesTheFullyDescribedPrinciple InAct MoreIn CausesIn esse ComponentOf σ.IsGod) :
    NecessaryGodConcreteAt σ m w := by
  obtain ⟨n, hr, hn⟩ := TruthCore.Results.Explanation.LocalDescent.actualRoot
    m holds exist explains w hCoh hLocal hEarlier hSome hPath
  have first : IsFirstBeing PriorSimply n := by
    intro x h
    rcases hEM (x = n) with he | he
    · exact he
    · exact (hr.2 x (hPrior x n he h)).elim
  have transfer := PerfectionReturn.transfer
    (gradesOf InAct MoreIn CausesIn esse) hPre hBeing hGrades hGenus hNo
  have named := GradesAtBeingRoutes.godOfRootAtBeing m w InAct MoreIn CausesIn esse
    PriorSimply ComponentOf σ.IsGod n hr first hEM hGenus hExisting hEsse (hGrades esse)
    hBeing transfer hNoComponent hFull
  exact ⟨n, named, hr.1.1, hr.1.2, hn⟩

open TruthCore.Causality.NecessaryClassicalGodRootControl (signature)
open TruthCore.Causality.RootPositiveIntellectWillControl (prior component)
open TruthCore.Explanation.ProducerTransfer (scene holds reasons arena)

/-- The hypotheses of viaLocalDescent coexist on the producer scene.
Here the recipient alone is absent at the other world. -/
theorem exampleOfLocalDescent : NecessaryGodConcreteAt signature scene false := by
  obtain ⟨⟨hc, hs, hn, he, hconc, hsome, hpath⟩, _, ground⟩ :=
    TruthCore.Results.Explanation.ProducerTransfer.jointTest.1 true
  have earlier := TruthCore.Results.Explanation.ExistenceAncestry.ofProducers
    scene holds some reasons (transferCause true) false false hs hn he hconc
  have descent := TruthCore.Results.Explanation.LocalDescent.ofGlobal arena false hs
  obtain ⟨_, ⟨⟨pre, being, _, _⟩, genus⟩, grades⟩ := PerfectionReturn.checks.1 true
  obtain ⟨old, _, _, _, _, naming, _, _⟩ :=
    (NecessaryClassicalGodRootControl.checks Classical.em).2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, parts, _, _⟩ := old
  exact viaLocalDescent signature scene false holds some reasons transferAct
    (transferMore true) (transferCause true) false prior component hc descent earlier hsome
    hpath Classical.em (fun _ _ _ h => ⟨trivial, Or.inl rfl, Or.inl rfl, h⟩)
    genus (fun _ _ => trivial) ground grades being pre PerfectionReturn.checks.2.1.1 parts naming

end TruthCore.Results.Causality.NamedNecessity
