import TruthCore.Causality.PerfectionReturn
import TruthCore.Causality.Round2PerfectionPrimacy

namespace TruthCore.Results.Causality.PerfectionReturn

open TruthCore.Causality.PerfectionReturn
open TruthCore.Causality.CausalMapsBatch1 (NoMutualEfficientCausation)
open TruthCore.Causality.Round2PerfectionPrimacy (PerfectionCausingInAnotherIsEfficient)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.UniversalPreexistence (UniversalSourcePreexistence)
open TruthCore.Causality.GodMaximalCausal (MoreInIsAsymmetric)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

theorem transfer {W B T R : Type} (F : GradesFrame W B T R)
    (hPre : UniversalSourcePreexistence F)
    (hBeing : ActualityOnlyInsofarAsBeingReading F.InAct F.esse)
    (hGrades : GradesByApproachToAMaximumReading F.InAct F.MoreIn)
    (hGenus : MaximumInGenusCausesAllInGenusReading F.InAct F.MoreIn F.CausesIn)
    (hNo : NoReturn F) :
    UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse := by
  sorry

theorem noReturn {W B T R : Type} (F : GradesFrame W B T R)
    (hTransfer : UniversalCauseTransfersPerfections F.InAct F.CausesIn F.esse)
    (hMore : CauseOfQualityInAnotherIsMoreSuchReading F.CausesIn F.MoreIn)
    (hAsym : MoreInIsAsymmetric F.MoreIn) :
    NoReturn F := by
  sorry

theorem fromEfficiency {W B T R : Type} (F : GradesFrame W B T R)
    (EfficientlyCausesIn : B → B → R → Prop)
    (hBridge : PerfectionCausingInAnotherIsEfficient F.CausesIn EfficientlyCausesIn)
    (hApart : NoMutualEfficientCausation EfficientlyCausesIn) :
    NoReturn F := by
  sorry

theorem checks : Control.Checks := by
  sorry

end TruthCore.Results.Causality.PerfectionReturn
