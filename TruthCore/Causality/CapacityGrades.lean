module

public import TruthCore.Causality.DeiFiliusAttributeField
public import TruthCore.Results.Causality.ParticipatedEsseScale.Solution

/-! Analyst tests for grades within a capacity. The selected determinations
are respects of the same act relation on both sides of each causal edge. -/

@[expose] public section
namespace TruthCore.Causality.CapacityGrades
open TruthCore.Causality.CartesianAdequacy (AtLeastAsMuchDegreeInTotalCause gradesOf)
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.DeiFiliusAttributeField (ExcessInBeingIsExcessInAct)
open TruthCore.Causality.ParticipatedEsseScale
open TruthCore.Causality.Round3FourthWay (MoreInExceedsDegree)
open TruthCore.Case.Catholicism.CauseOfBeingHasBeing (CauseOfABeingHasBeing)
open TruthCore.Latin.Aquinas.SummaTheologiae
open PrimaPars.Question3.Article4 (Profile)

variable {B P R D : Type}

/-- Retain exactly causes at esse of bearers actual at esse. Only the
cause field of this adapter enters the represented adequacy test. -/
def actualEdges (p : Profile B P R) : GradesFrame Unit B Unit R :=
  gradesOf p.InAct (fun _ _ _ => False)
    (fun c x r => r = p.esse ∧ p.CausesIn c x p.esse ∧ p.InAct x p.esse) p.esse

/-- On the selected inventory every threshold at or below an actual
bearer's degree is met. Distinct tasks at one level can violate this. -/
def MeetsThresholds [Preorder D] (p : Profile B P R) (selected : R → Prop)
    (level : R → D) (degree : R → B → D) : Prop :=
  ∀ x, p.InAct x p.esse → ∀ r, selected r → level r ≤ degree p.esse x → p.InAct x r

/-- Quantifying over all totality filters tests even partial causes.
Actuality of the cause and transfer outside the scale remain separate. -/
def TransferCriterion : Prop :=
  ∀ {B P R D : Type} [Preorder D] (p : Profile B P R) (selected : R → Prop)
    (level : R → D) (degree : R → B → D),
    ActualityOnlyInsofarAsBeingReading p.InAct p.esse →
    OwnDegreeFromRealizedLevels p selected p.InAct level degree →
    MeetsThresholds p selected level degree →
    (PerfectionsOfEffectPreexistInCauseReading p.InAct p.CausesIn p.esse ↔
      CauseOfABeingHasBeing p.InAct p.CausesIn p.esse ∧
      (∀ total, AtLeastAsMuchDegreeInTotalCause (actualEdges p) total degree) ∧
      ∀ c x r, p.CausesIn c x p.esse → ¬ selected r → p.InAct x r → p.InAct c r)

namespace Control

/-- A structural analogy only. False supplies true's esse. Zero stands
for esse. The other respects test the peak available at a single port.
The concentrated end is designated independently of the direction of supply. -/
def ports (high x : Bool) : Nat × Nat := route (x == high) (1, 1)

def fine (high : Bool) : Profile Bool Bool Nat where
  InAct := fun x k => detected (ports high x) k
  CausesIn := fun c x k => c = false ∧ x = true ∧ k = 0
  esse := 0
  essenceOf := id
  esseOf := id
  essentialPrinciplesAloneSufficeForEsse := fun _ => False

def degree (high : Bool) (_ : Nat) (x : Bool) : Nat := if x = high then 2 else 1

def more (high : Bool) (k : Nat) (y x : Bool) : Prop :=
  k = 0 ∧ degree high 0 x < degree high 0 y

/-- Restrict the same inventory to esse and ability at level one. -/
def basic (b : Bool) : Nat := if b then 1 else 0

def coarse (x b : Bool) : Prop := (fine true).InAct x (basic b)

/-- A different interpretation of the acts cannot repair an effect
outranking its cause with the comparison and edge held fixed. -/
def Conflict : Prop :=
  ∀ {W B T R : Type} (F : GradesFrame W B T R) (c x : B),
    F.CausesIn c x F.esse → F.MoreIn F.esse x c →
    ¬ (ExcessInBeingIsExcessInAct F.InAct F.MoreIn F.esse ∧
      PerfectionsOfEffectPreexistInCauseReading F.InAct F.CausesIn F.esse)

def Checks : Prop :=
  Conflict ∧
  PerfectionsOfEffectPreexistInCauseReading coarse
    (fun c x r => (fine true).CausesIn c x (basic r)) false ∧
  ¬ ExcessInBeingIsExcessInAct coarse (fun r => more true (basic r)) false ∧
  (∀ h, MoreSuchHasThePerfectionReading (fine h).InAct (more h) ∧
    MoreInExceedsDegree (more h) (degree h) ∧
    OwnDegreeFromRealizedLevels (fine h) (fun _ => True) (fine h).InAct id (degree h) ∧
    MeetsThresholds (fine h) (fun _ => True) id (degree h) ∧
    ExcessInBeingIsExcessInAct (fine h).InAct (more h) 0) ∧
  more false 0 false true ∧
  PerfectionsOfEffectPreexistInCauseReading (fine false).InAct (fine false).CausesIn 0 ∧
  more true 0 true false ∧
  ¬ PerfectionsOfEffectPreexistInCauseReading (fine true).InAct (fine true).CausesIn 0

/-- Each bearer meets just one of two equally rated tasks. -/
def skills : Profile Bool Bool (Option Bool) where
  InAct := fun x r => r = none ∨ r = some x
  CausesIn := fun c x r => c = false ∧ x = true ∧ r = none
  esse := none
  essenceOf := id
  esseOf := id
  essentialPrinciplesAloneSufficeForEsse := fun _ => False

/-- All the remaining conditions of the criterion hold. -/
def TaskTest : Prop :=
  let chosen := fun r : Option Bool => r ≠ none
  let rank := fun (_ : Option Bool) (_ : Bool) => (1 : Nat)
  ActualityOnlyInsofarAsBeingReading skills.InAct skills.esse ∧
  OwnDegreeFromRealizedLevels skills chosen skills.InAct (fun _ => 1) rank ∧
  CauseOfABeingHasBeing skills.InAct skills.CausesIn skills.esse ∧
  (∀ total, AtLeastAsMuchDegreeInTotalCause (actualEdges skills) total rank) ∧
  (∀ c x r, skills.CausesIn c x skills.esse → ¬ chosen r →
    skills.InAct x r → skills.InAct c r) ∧
  ¬ MeetsThresholds skills chosen (fun _ => 1) rank ∧
  ¬ PerfectionsOfEffectPreexistInCauseReading skills.InAct skills.CausesIn skills.esse

end Control
end TruthCore.Causality.CapacityGrades
