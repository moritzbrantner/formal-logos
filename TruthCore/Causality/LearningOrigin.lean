module

public import TruthCore.Causality.AcquiredHistoryTransfer
public import TruthCore.Causality.RootJudgment
public import TruthCore.Logic.RootDescent
public import TruthCore.Mereology.UniversalFusionBoundary

/-! Analyst test of the first productive inputs to an acquired skill.
Events, bearers and their dependence for being stay separate. -/
@[expose] public section

namespace TruthCore.Causality.LearningOrigin
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ExerciseContribution (Step)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Latin.Aquinas.SummaTheologiae (CausesAllInGenus)
open TruthCore.Mereology.UniversalFusionBoundary (DistinctCause)

variable {W B T R E I S : Type} (m : Exercise B E I S) (sel : B → E → Prop)
  (F : GradesFrame W B T R)

/-- An event with no earlier productive input in this record. The history
includes the endpoint itself, so an isolated selected event is a start. -/
def FirstInput (v u : E) : Prop :=
  Relation.ReflTransGen (Step m) u v ∧ ∀ z, ¬ Step m z u

/-- Only the histories under investigation need terminate. -/
def Terminating : Prop := ∀ a v, sel a v → Acc (Step m) v

/-- Select an event of another bearer for a universal source of being.
Every event in its productive history, including itself, has a bearer in
act in being. An enabler need not be a productive ancestor. -/
def Situated : Prop :=
  ∀ a v, sel a v → CausesAllInGenus F.InAct F.CausesIn F.esse a ∧
    m.bearer v ≠ a ∧ ∀ u, Relation.ReflTransGen (Step m) u v → F.InAct (m.bearer u) F.esse

/-- Contested bridge. No productive start in a selected history is
exercised by someone who owes being to another. Applies to every start,
even when some other branch already transmits the source's work. -/
def IndependentStarts : Prop :=
  ∀ a v, sel a v → ∀ u, FirstInput m v u →
    ¬ DistinctCause (fun c x => F.CausesIn c x F.esse) (m.bearer u)

/-- If no productive path arrives from the named source, there is a start
and every start is borne by someone else whose being that source causes.
The alternatives in the displayed disjunction can overlap. -/
def OriginAlternative : Prop :=
  ∀ a v, sel a v →
    (∃ u, m.bearer u = a ∧ Relation.TransGen (Step m) u v) ∨
    ((∃ u, FirstInput m v u) ∧ ∀ u, FirstInput m v u →
      m.bearer u ≠ a ∧ F.CausesIn a (m.bearer u) F.esse)

end TruthCore.Causality.LearningOrigin
