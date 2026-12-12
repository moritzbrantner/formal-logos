import TruthCore.Causality.RootPanel
import TruthCore.Results.Causality.RootReplacement.Applications
import TruthCore.Results.Modal.FiniteHitting.Solution

namespace TruthCore.Results.Causality.RootPanel
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.RootPanel
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootReplacement (Supplied Reflected)
open TruthCore.Causality.SubtractionArgument (ConcretePresence NoNewcomer SubtractableAt)
open TruthCore.Case.Catholicism.StageOne.NecessaryIndividual
open TruthCore.Modal.FiniteHitting (Hitting component)
open TruthCore.Results.Modal.FiniteHitting (hitting_deRe oneFinite_hitting survivor)

theorem subtract {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w) :
    SubtractableAt m w := by
  sorry

theorem necessary {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hp : Panel m w) : NecessaryActualRootAt m w := by
  sorry

theorem panel {W B : Type} (m : Profile W B) (w : W)
    (hr : ActualReflexive m.ontic w)
    (ha : AbsenceAmalgamation m.ontic.frame (ConcretePresence m) w)
    (hs : Supplied m w) (hb : Reflected m w) (hf : Sparse m w) :
    Panel m w := by
  sorry

theorem comparison : Comparison := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.RootPanel
