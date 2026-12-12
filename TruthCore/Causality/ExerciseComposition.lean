module

public import TruthCore.Causality.ExerciseAlternatives
public import TruthCore.Causality.BorrowedRegionEntry

/-! Analyst test of composition at esse. One profile, one exercise record.
An entry admits a derivation consuming no contributor belonging to the
intermediate bearer. Its enablers may belong to that bearer. -/

@[expose] public section
namespace TruthCore.Causality.ExerciseComposition

open TruthCore.Causality.AcquiredHistoryTransfer (CreditWarrantsCause)
open TruthCore.Causality.BorrowedRegionEntry (Entry)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.ExerciseAlternatives (Marked)
open TruthCore.Causality.ExerciseContribution (Step Credit ThroughAt Realized)
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)
open TruthCore.Latin.Aquinas.DeEnte (ActualEsseCause)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)

variable {B P R E G S : Type} (p : Profile B P R) (m : Exercise B E G S)
  (tag : E → R) (I : E → Prop)

/-- Each actual distinct cause has a supplied exercise on a productive
path to the recipient's esse. The exercise can itself be intrinsic. -/
def SuppliedExercises : Prop :=
  m.coherent ∧ ∀ b c, ActualEsseCause p b c →
    ∃ x v, m.bearer x = b ∧ m.bearer v = c ∧ tag v = p.esse ∧
      Supply m.exercisedGroups I x ∧ Relation.TransGen (Step m) x v

/-- Credit at one token alone does not give this uniformity. -/
def UniformReceipt : Prop :=
  ∀ a b, ActualEsseCause p a b → ∀ e, m.occurs m.actual e → m.bearer e = b →
    tag e = p.esse → ∃ u, m.bearer u = a ∧ Relation.TransGen (Step m) u e

/-- At a caused intermediary, every independently supplied input
contributing to the downstream recipient's esse is itself at esse.
Only entries on such paths are constrained. -/
def EntriesAtEsse : Prop :=
  ∀ a b c, ActualEsseCause p a b → ActualEsseCause p b c →
    ∀ e v, Entry m.exercisedGroups I {u | m.bearer u = b} e →
      m.bearer v = c → tag v = p.esse → Relation.TransGen (Step m) e v → tag e = p.esse

/-- A missing attribution forces an input to the supplied exercise that
lies outside the intermediate bearer's esse. Its mark reaches the exercise
even in the presence of alternative records. Nonintrinsic entry requires an
exercised record with exclusively outside contributors. The record could
be empty. A contributor could belong to the recipient. -/
def MissedCredit : Prop :=
  ∀ a b c, ActualEsseCause p a b → ActualEsseCause p b c → ¬ p.CausesIn a c p.esse →
    ∃ e x v, m.bearer x = b ∧ m.bearer v = c ∧ tag v = p.esse ∧
      Supply m.exercisedGroups I x ∧ Relation.TransGen (Step m) x v ∧
      Entry m.exercisedGroups I {u | m.bearer u = b} e ∧ tag e ≠ p.esse ∧
      Marked m.exercisedGroups I e x ∧ Relation.TransGen (Step m) e v ∧
      (∀ u, m.bearer u = a → ¬ Relation.TransGen (Step m) u e) ∧
      (I e ∨ ∃ g, m.exercisedGroups.admitted g ∧ m.groups.effect g = e ∧
        ∀ d ∈ m.groups.contributors g, m.bearer d ≠ a ∧ m.bearer d ≠ b ∧
          Step m d e ∧ p.CausesIn (m.bearer d) c p.esse)

/-- For each distinct actual giver, productive paths also reach the
intermediary's independent inputs outside esse that contribute to
the recipient's esse. No uniformity over unrelated inputs. -/
def OtherEntriesReached : Prop :=
  ∀ a b c, ActualEsseCause p a b → ActualEsseCause p b c →
    ∀ e v, Entry m.exercisedGroups I {u | m.bearer u = b} e →
      m.bearer v = c → tag v = p.esse → Relation.TransGen (Step m) e v →
      tag e ≠ p.esse → ∃ u, m.bearer u = a ∧ Relation.TransGen (Step m) u e

namespace Test
open TruthCore.Causality.ExerciseContribution.Press (Role Respect)
open TruthCore.Explanation.BorrowedExercise (Lent)

inductive Event | source | drive | being | power | stroke | result deriving DecidableEq
inductive Row | viaBeing | localPower | separateGift | joint | split deriving DecidableEq

def owner : Event → Role
  | .source | .drive => .giver
  | .result => .patient
  | _ => .agent

def respect (r : Row) : Event → Respect
  | .source | .being | .result => .esse
  | .power => if r = .split then .esse else .work
  | _ => .work

/-- Each row retains all six events and the productive power-to-stroke
and stroke-to-result links. The presence of the agent enables the stroke.
The result stands for esse by stipulation, with no press or change of
quality interpreted as conferring existence. -/
def input (r : Row) : Event → Event → Prop
  | .being, u => u = .source
  | .power, u => (r = .viaBeing ∧ u = .being) ∨ (r = .separateGift ∧ u = .drive)
  | .stroke, u => u = .power
  | .result, u => u = .stroke ∨ (r = .joint ∧ u = .drive)
  | _, _ => False

def active (r : Row) : Event → Prop
  | .being | .stroke | .result => True
  | .power => r = .viaBeing ∨ r = .separateGift
  | _ => False

def trial (r : Row) : Exercise Role Event Event Unit where
  groups := {
    contributors := input r
    enablers := fun g u => g = .stroke ∧ u = .being
    effect := id
    admitted := active r }
  occurs _ _ := True
  bearer := owner
  actual := ()
  allowed _ := True
  exercised := active r

def seed (r : Row) (e : Event) := ¬ active r e

def profile (r : Row) : Profile Role Unit Respect where
  InAct := Realized (trial r) (respect r)
  CausesIn := Credit (trial r) (respect r)
  esse := .esse
  essenceOf _ := ()
  esseOf _ := ()
  essentialPrinciplesAloneSufficeForEsse _ := False

def Tests : Prop :=
  ∀ r, let m := trial r
       let p := profile r
       let t := respect r
       ActualEsseCause p .giver .agent ∧ ActualEsseCause p .agent .patient ∧
       Step m .source .being ∧ Step m .power .stroke ∧ Step m .stroke .result ∧
       Lent m m.actual .stroke ∧ SuppliedExercises p m t (seed r) ∧
       CreditWarrantsCause m t p.CausesIn ∧
       (UniformReceipt p m t ↔ r ≠ .split) ∧
       (EntriesAtEsse p m t (seed r) ↔ r = .viaBeing ∨ r = .split) ∧
       (ThroughAt m .stroke .result .giver .agent .patient ↔
         r = .viaBeing ∨ r = .separateGift) ∧
       (p.CausesIn .giver .patient p.esse ↔
         r = .viaBeing ∨ r = .separateGift ∨ r = .joint) ∧
       (ActualEsseCauseComposes p ↔ p.CausesIn .giver .patient p.esse)

/-- The extra contribution to the power suffices for the weaker
condition. A contribution only at the result can miss the power. -/
def EntryComparison : Prop :=
  (let r := Row.separateGift
   OtherEntriesReached (profile r) (trial r) (respect r) (seed r) ∧
   ¬ EntriesAtEsse (profile r) (trial r) (respect r) (seed r) ∧
   ActualEsseCauseComposes (profile r)) ∧
  (let r := Row.joint
   ¬ OtherEntriesReached (profile r) (trial r) (respect r) (seed r) ∧
   ActualEsseCauseComposes (profile r))

end Test
end TruthCore.Causality.ExerciseComposition
