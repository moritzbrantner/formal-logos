module

public import TruthCore.Modal.ReverseOntologicalSymmetry

@[expose] public section

namespace TruthCore.Results.Modal.ReverseOntologicalSymmetry
open TruthCore.Causality.ActualEuclidean (EuclideanAt)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Modal.ModalOntologicalCase
open TruthCore.Modal.ReverseOntologicalSymmetry

/-- Collin's step: dependence and `P` at `w` put a concrete GOD_4 at `w`; the
actual conditional spreads it to every accessible world, including the one
possible absence supplies. -/
theorem reverseExcludesDependence : ReverseExcludesDependence := by
  intro W σ m d P w hCond hP hBridge ⟨v, hv, hAbsent⟩ hDepends
  exact hAbsent (hCond (hBridge hDepends hP) v hv)

/-- Forward: possible existence and the boxed conditional give necessity at the
accessible G-world, and Euclidean access at `w` carries it to every world
accessible from `w`, so `P → G` holds there trivially (the transport step of
`ModalOntologicalCase.necessaryConcreteOfModal`). Reverse: Collin's step
`reverseExcludesDependence` with strict requirement itself as the dependence
reading; reflexivity supplies the bridge. -/
theorem strictRequirementMirror : StrictRequirementMirror := by
  intro W σ m P w
  refine ⟨?_, ?_⟩
  · rintro hEuclidean hIf ⟨v, hwv, hGv⟩ u hwu _
    exact hIf v hwv hGv u (hEuclidean v u hwv hwu)
  · intro hCond hReflexive hP hAbsent
    exact reverseExcludesDependence σ m ⟨PopulationRequiresGodAt σ m⟩ P w hCond hP
      (fun hRequires hPw => hRequires w hReflexive hPw) hAbsent

/-- The omission, nonvacuity and agnosticism controls. -/
theorem controls : TruthCore.Modal.ReverseOntologicalSymmetry.Controls := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp [EuclideanAt, ActualReflexive, GodPossiblyExistsAt, GodNecessaryIfExistentAt,
    GodPossiblyAbsentAt, GodActualConditionalAt, PopulationRequiresGodAt,
    EssentiallyDependsAt, NotEssentiallyDependentAt, DependenceGivesActualGodAt,
    GodConcreteExists, GodConcretePresent, TruthCore.Modal.NecessaryIfExistent.NecessaryIf,
    TruthCore.Modal.NecessaryIfExistent.PossibleExistence,
    TruthCore.Modal.NecessaryIfExistent.PossibleNonexistence,
    TruthCore.Modal.NecessaryIfExistent.ActualConditional,
    TruthCore.Modal.FrameBox.FrameNecessaryAt,
    TruthCore.Isabelle.AFP.GoedelGod.Dia,
    onlyHere, nobody, fixedOne, boolProfile, frameProfile, ascendingLate, toTrueNobody,
    dependsAlways, dependsNever, everywhere, onlyFalse, boolSignature]

end TruthCore.Results.Modal.ReverseOntologicalSymmetry
