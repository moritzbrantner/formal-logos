module

public import TruthCore.Causality.ProductiveDeletion
public import TruthCore.Logic.InvestigatorAssent
public import TruthCore.Explanation.InquiryPresence

/-! Analyst comparison for #143. Attribution deferred. An allowed change of
occurrences is distinct from deleting contributor records. The test needs
independent grounds for the inventory of enabling conditions. -/

@[expose] public section
namespace TruthCore.Causality.MatchedExercise

open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Causality.ExerciseContribution (Step ThroughAt Credit)
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ProductiveDeletion (withoutInputs)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)

variable {B E G S : Type}

/-- An exercised, supplied stroke is lost with one input. All other
seeds and every recorded enabler remain. The selected input need not
be a seed. Joint sufficiency is relative to the allowed scenarios. -/
def Matched (m : Exercise B E G S) (I : E → Prop) (u t : E) (s : S) : Prop :=
  m.coherent ∧ m.allowed s ∧ u ≠ t ∧ m.occurs m.actual u ∧
  ¬ m.occurs s u ∧ ¬ m.occurs s t ∧ Supply m.exercisedGroups I t ∧
  (∀ e, I e → e ≠ u → m.occurs s e) ∧
  ∀ g, m.exercised g → m.jointlySufficient g ∧
    ∀ e ∈ m.groups.enablers g, m.occurs s e

/-- The outgoing productive step is independently supplied. Its tag
selects the very respect at issue. No attribution to a grades frame here. -/
def Criterion : Prop :=
  ∀ (B E G S R : Type) (m : Exercise B E G S) (I : E → Prop) (u t v : E)
    (s : S) (tag : E → R), Matched m I u t s → Step m t v →
    ¬ Supply (withoutInputs m.exercisedGroups {u}) I t ∧
    ThroughAt m t v (m.bearer u) (m.bearer t) (m.bearer v) ∧
    Credit m tag (m.bearer u) (m.bearer v) (tag v) ∧
    Credit m tag (m.bearer t) (m.bearer v) (tag v)

namespace Test
open TruthCore.Causality.RetainedGround.Model (Role fork)
open TruthCore.Causality.RetainedGround.Model.Role
open TruthCore.Causality.DirectRootSupply.Control (frame Genus)
open TruthCore.Causality.Grades (GradesFrame)

inductive Event | origin | agent | drive | gate | power | stroke | reserve | result
  deriving DecidableEq
inductive Row | relay | latch | doubleLatch deriving DecidableEq
open Event Row

/-- Two switches change the drive and a known enabling condition.
The other intermediary also contributes to the result. -/
def owner : Event → Role
  | origin | drive => source
  | reserve => middle true
  | result => recipient
  | _ => middle false

def response (r : Row) (s : Bool × Bool) : Event → Prop
  | drive => s.1 = true
  | gate => s.2 = true
  | stroke => s.2 = true ∧ (r = latch ∨ s.1 = true)
  | _ => True

/-- The false record supplies the stroke, the true one the result.
Both latch cases use a local power. In doubleLatch the drive is also
required to release it. -/
def trial (r : Row) : Exercise Role Event Bool (Bool × Bool) where
  groups := {
    contributors := fun g u => if g then u = stroke ∨ u = reserve
      else u = power ∨ (r = relay ∧ u = drive)
    enablers := fun g u => if g then False
      else u = agent ∨ u = gate ∨ (r = doubleLatch ∧ u = drive)
    effect := fun g => if g then result else stroke
    admitted := fun _ => True }
  bearer := owner
  occurs := response r
  allowed _ := True
  actual := (true, true)
  exercised _ := True

def seed (u : Event) := u ≠ stroke ∧ u ≠ result

/-- Exact attribution for this recipient in this respect from the
selected terminal record. Other effects are outside this comparison. -/
def Fits (r : Row) (mediated : Bool) (F : GradesFrame Unit Role Unit Bool) (d : Bool) :=
  ∀ a, F.CausesIn a recipient d ↔ ∃ u, owner u = a ∧
    if mediated then Relation.TransGen (Step (trial r)) u result
    else Step (trial r) u result

def live (r : Row) (mediated : Bool) : Set Bool :=
  {b | Fits r mediated (frame b false) false}

def law (b : Bool) := Genus (frame b false)

/-- Assignment for a result outside esse. Only the other respect
receives the extended attribution. -/
def work : GradesFrame Unit Role Unit Bool :=
  {frame false false with CausesIn := fun a x d => (frame d false).CausesIn a x d}

def Controls : Prop :=
  (∀ r, let m := trial r
    m.coherent ∧ (∀ g, m.jointlySufficient g) ∧ Supply m.exercisedGroups seed stroke ∧
    Step m stroke result ∧ ¬ m.occurs (false, false) stroke ∧
    (∀ s, m.occurs s origin ∧ m.occurs s agent ∧ m.occurs s result) ∧
    (m.occurs (false, true) stroke ↔ r = latch) ∧
    (Matched m seed drive stroke (false, true) ↔ r = relay) ∧
    (ThroughAt m stroke result source (middle false) recipient ↔ r = relay) ∧
    live r false = {false} ∧ live r true = {decide (r = relay)}) ∧
  (∀ s e, (trial relay).occurs s e ↔ (trial doubleLatch).occurs s e) ∧
  (∀ w, fork.ontic.ExistsAt w recipient) ∧
  Fits relay true work true ∧ ¬ Genus work ∧
  (∀ b, law b ↔ b ∈ TruthCore.Logic.InvestigatorAssent.Control.events 3) ∧
  AssentRequired (live relay true) law ∧
  (∀ r, AssentRequired (live r false) (fun b => ¬ law b)) ∧
  AssentRequired (live doubleLatch true) (fun b => ¬ law b) ∧
  (∀ answer, Permitted (live relay true ∪ live relay false) law answer) ∧
  (∀ answer, Permitted (live relay true ∪ live doubleLatch true) law answer)

end Test
end TruthCore.Causality.MatchedExercise
