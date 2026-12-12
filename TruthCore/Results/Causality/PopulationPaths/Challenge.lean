import TruthCore.Causality.PopulationPaths

namespace TruthCore.Results.Causality.PopulationPaths
open TruthCore.Causality.PopulationPaths
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SubtractionArgument (ConcretePresence NoNewcomer)
open TruthCore.Causality.RootCoexistence (Local Stable Together)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual (AbsenceAmalgamation)
open TruthCore.Modal (Frame)
open TruthCore.Isabelle.AFP.NotesOnGoedel.GoedelVariantHOML1 (ExistsAt)

theorem linked {W B : Type} (F : Frame W) (p : ExistsAt W B) (w : W)
    (h : AbsenceAmalgamation F p w) : Linked F p w := by
  sorry

theorem upward {W B : Type} (m : Profile W B) (w : W)
    (h : Stable m w) : Upward m w := by
  sorry

theorem together {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w)
    (hp : Linked m.ontic.frame (ConcretePresence m) w) (hu : Upward m w) :
    Together m w := by
  sorry

theorem stable {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w)
    (hp : Linked m.ontic.frame (ConcretePresence m) w) (hu : Upward m w) :
    Stable m w := by
  sorry

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w) (hl : Local m w)
    (hp : Linked m.ontic.frame (ConcretePresence m) w) (hu : Upward m w) :
    NecessaryActualRootAt m w := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.PopulationPaths
