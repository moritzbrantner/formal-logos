module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Order.WellFoundedSet
public import TruthCore.Causality.CartesianAdequacy
public import TruthCore.Causality.ClosedGroundingRoots
public import TruthCore.Causality.DirectEsseRootUniquenessAtBeing
public import TruthCore.Causality.Round3FourthWay
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question2.Article3QuartaViaAscent

/-! Analyst comparison at the esse respect of a shared grades frame.
The topology and comparisons are independent data. Neither an ordered scale
nor a map from causes or grounding into the comparison is assumed. -/

@[expose] public section
namespace TruthCore.Causality.CompactGrades
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.ClosedGroundingRoots.Control (limitGrade regressGrade)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Causality.Round3FourthWay (NoInfiniteAscentInBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae (MoreSuchHasThePerfectionReading)
variable {W B T R : Type}

/-- Compactness concerns the bearers in this dictionary of act. -/
def CompactBearers (F : GradesFrame W B T R) (τ : TopologicalSpace B) : Prop :=
  @IsCompact B τ {x | F.InAct x F.esse}

/-- For each fixed y, the candidates strictly below y form an open set. -/
def OpenBelow (F : GradesFrame W B T R) (τ : TopologicalSpace B) : Prop :=
  ∀ y, @IsOpen B τ {x | F.MoreIn F.esse y x}

/-- No nonempty cycle of strict improvements, even through different
individuals. This does not require the primitive relation to be transitive. -/
def NoCycle (F : GradesFrame W B T R) : Prop :=
  ∀ x, ¬ Relation.TransGen (F.MoreIn F.esse) x x

/-- All individuals bear esse and there is no causation in these tests. -/
def testFrame (more : Unit → B → B → Prop) : GradesFrame Unit B Unit Unit :=
  gradesOf (fun _ _ => True) more (fun _ _ _ => False) ()

def LimitTest : Prop :=
  let τ := inferInstanceAs (TopologicalSpace (OnePoint Nat))
  let F := testFrame limitGrade
  CompactBearers F τ ∧ OpenBelow F τ ∧ NoCycle F ∧
  MoreSuchHasThePerfectionReading F.InAct F.MoreIn ∧
  GradesToMaximumAtBeing F.InAct F.MoreIn F.esse ∧
  ¬ NoInfiniteAscentInBeing F.MoreIn F.esse ∧
  ¬ (∃ x, ∀ y, y ≠ x → F.CausesIn x y F.esse)

def Failures : Prop :=
  let N := testFrame regressGrade
  let C := testFrame (fun _ (x y : Bool) => x ≠ y)
  let A := gradesOf (fun (x : Bool) (_ : Unit) => x = false)
    (fun _ x y => x = true ∧ y = false) (fun _ _ _ => False) ()
  (NoCycle N ∧ MoreSuchHasThePerfectionReading N.InAct N.MoreIn ∧
    OpenBelow N ⊥ ∧ ¬ CompactBearers N ⊥ ∧
    CompactBearers N ⊤ ∧ ¬ OpenBelow N ⊤ ∧
    ¬ GradesToMaximumAtBeing N.InAct N.MoreIn N.esse) ∧
  (CompactBearers C ⊥ ∧ OpenBelow C ⊥ ∧
    MoreSuchHasThePerfectionReading C.InAct C.MoreIn ∧ ¬ NoCycle C ∧
    ¬ GradesToMaximumAtBeing C.InAct C.MoreIn C.esse) ∧
  (CompactBearers A ⊥ ∧ OpenBelow A ⊥ ∧ NoCycle A ∧
    ¬ MoreSuchHasThePerfectionReading A.InAct A.MoreIn ∧
    ¬ GradesToMaximumAtBeing A.InAct A.MoreIn A.esse)

end TruthCore.Causality.CompactGrades
