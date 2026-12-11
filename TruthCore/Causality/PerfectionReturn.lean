module

public import TruthCore.Causality.UniversalPreexistence
public import TruthCore.Causality.DirectEsseRootUniquenessAtBeing
public import TruthCore.Causality.GodMaximalCausal
public import TruthCore.Causality.SpineRivalsRootEsse

/-!
# Can a recipient cause a perfection in the universal source of esse?

Analyst tests of b26c10a0, attribution deferred. Keep the shared grades frame.
The comparison concerns CAUSE_2 in both directions. No restriction on
EfficientlyCausesIn, motion, or reciprocal dependence generally is assumed.
-/

@[expose] public section

namespace TruthCore.Causality.PerfectionReturn

open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.UniversalPreexistence (UniversalSourcePreexistence)
open TruthCore.Causality.GodMaximalCausal (MoreInIsAsymmetric)
open TruthCore.Greek.Aristotle.Metaphysics (CauseOfQualityInAnotherIsMoreSuchReading)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- Open. An actual bearer of r whose esse is caused by a distinct universal
source of esse does not cause r in that source. This includes r = esse.
It requires neither that the source exists nor that it gives anyone r. -/
def NoReturn {W B T R : Type} (F : GradesFrame W B T R) : Prop :=
  ∀ c, CausesAllInGenus F.InAct F.CausesIn F.esse c →
    ∀ x r, x ≠ c → F.CausesIn c x F.esse → F.InAct x r → ¬ F.CausesIn x c r

namespace Control

open TruthCore.Causality.SpineRivalsRootEsse (UniversalCauseLeavesPerfectionToSecondary)
open TruthCore.Causality.SpineRivalsRootEsse.Control (Tier tierMore conserveAct conserveCause)

/-- The assumptions about possession and actuality, plus the two
comparative premises used for the reverse implication. -/
def Shared {W B T R : Type} (F : GradesFrame W B T R) : Prop :=
  UniversalSourcePreexistence F ∧
  ActualityOnlyInsofarAsBeingReading F.InAct F.esse ∧
  CauseOfQualityInAnotherIsMoreSuchReading F.CausesIn F.MoreIn ∧
  MoreInIsAsymmetric F.MoreIn

def Common {W B T R : Type} (F : GradesFrame W B T R) : Prop :=
  Shared F ∧ MaximumInGenusCausesAllInGenusReading F.InAct F.MoreIn F.CausesIn

def table (b : Bool) : GradesFrame Unit TransferRole Unit Bool :=
  gradesOf transferAct (transferMore b) (transferCause b) false

/-- Put the same three tiers in each respect of the existing conservation
example. The top causes esse but the maker alone gives skill to the made. -/
def tiers : GradesFrame Unit Tier Unit Bool :=
  gradesOf conserveAct (fun _ => tierMore ()) conserveCause false

/-- Zero causes every other individual's esse. In skill, each positive
individual has a more skilled successor who causes its skill. No one causes
zero's skill. The strict comparison is unbounded in skill alone. -/
def unbounded : GradesFrame Unit Nat Unit Bool :=
  gradesOf (fun _ _ => True)
    (fun r y x => if r then y > x else y = 0 ∧ x ≠ 0)
    (fun y x r => if r then x ≠ 0 ∧ y = x + 1 else y = 0 ∧ x ≠ 0) false

/-- The two four-role tables test omission of NoReturn. The tiers test
restricting the genus rule to esse. The countable interpretation tests replacing attainment for all respects by its instance
at esse, leaving both reverse premises in force. -/
def Checks : Prop :=
  (∀ b, TransferModelBackground b ∧ Common (table b) ∧
    GradesByApproachToAMaximumReading transferAct (transferMore b)) ∧
  (NoReturn (table true) ∧ UniversalCauseTransfersPerfections transferAct (transferCause true) false) ∧
  (transferCause false .source .producer false ∧ transferCause false .producer .source true ∧
    UniversalCauseLeavesPerfectionToSecondary transferAct (transferCause false) false ∧
    ¬ NoReturn (table false) ∧
    ¬ UniversalCauseTransfersPerfections transferAct (transferCause false) false) ∧
  (Shared tiers ∧ NoReturn tiers ∧
    GradesByApproachToAMaximumReading tiers.InAct tiers.MoreIn ∧
    MaximumInBeingCausesAllBeingsReading tiers.InAct tiers.MoreIn tiers.CausesIn tiers.esse ∧
    ¬ MaximumInGenusCausesAllInGenusReading tiers.InAct tiers.MoreIn tiers.CausesIn ∧
    UniversalCauseLeavesPerfectionToSecondary tiers.InAct tiers.CausesIn tiers.esse ∧
    ¬ UniversalCauseTransfersPerfections tiers.InAct tiers.CausesIn tiers.esse) ∧
  (Common unbounded ∧ NoReturn unbounded ∧
    GradesToMaximumAtBeing unbounded.InAct unbounded.MoreIn unbounded.esse ∧
    ¬ GradesByApproachToAMaximumReading unbounded.InAct unbounded.MoreIn ∧
    UniversalCauseLeavesPerfectionToSecondary unbounded.InAct unbounded.CausesIn unbounded.esse ∧
    ¬ UniversalCauseTransfersPerfections unbounded.InAct unbounded.CausesIn unbounded.esse)

end Control
end TruthCore.Causality.PerfectionReturn
