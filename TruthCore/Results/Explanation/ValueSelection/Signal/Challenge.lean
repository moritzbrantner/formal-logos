import TruthCore.Explanation.ValueSelection.Signal
import TruthCore.Results.Explanation.ValueSelection.Inputs.Solution

namespace TruthCore.Results.Explanation.ValueSelection.Signal

open TruthCore.Explanation.AbstractValueFoundation
open TruthCore.Explanation.ValueSelection.Inputs
open TruthCore.Explanation.ValueSelection.Inputs.Pair (Datum table)
open TruthCore.Explanation.ValueSelection.Signal
open TruthCore.Explanation.ObjectiveProbability (uniformLaw)
open TruthCore.Causality.SelectionScope (Outcome)
open TruthCore.Causality.BruteFoundationBoundary (NecessaryConcreteAt)

theorem necessaryConcreteOfSignal {W B X S : Type} (V : ValueAccount W B X)
    (concrete : B → Prop) (grounds : W → B → B → Prop) (signal : W → S) (w : W)
    (hT : ExistenceThroughRealization V) (hC : SignalCoverageAt V signal w)
    (hS : SharedPresenceAt V concrete signal w) :
    NecessaryConcreteAt ⟨V.ontic, concrete, grounds⟩ w := by
  sorry

theorem signalCertificate : SignalCertificate := by
  sorry

end TruthCore.Results.Explanation.ValueSelection.Signal
