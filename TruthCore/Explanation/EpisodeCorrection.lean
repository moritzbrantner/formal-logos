module

public import TruthCore.Explanation.RecipientReports
public import TruthCore.Logic.CognitiveReplacement
public import TruthCore.Logic.CorrectionCriterion

/-!
# Withdrawing a report about an interval (#2145, X1)

Analyst test, attribution deferred. One recipient suffers at both endpoints.
Between them lie n successive slots. Pain at every slot makes one continuous
episode by stipulation. Any relief separates the endpoint episodes. Only
those two descriptions of suffering and one pleasure enter the recommendation.
Interior reports bear on identity alone. See docs/notes/episode-correction.md.
-/

@[expose] public section

namespace TruthCore.Explanation.EpisodeCorrection

open TruthCore.Explanation.RecipientReports
open TruthCore.Logic.CognitiveReplacement
open TruthCore.Logic.CorrectionCriterion
open TruthCore.Alternatives.ChineseRoom (SameBehaviour)

abbrev Evidence (n : Nat) := Fin n → Option Bool

variable {n : Nat}

/-- A slot records pain (true), relief (false), or no observation. -/
def Fits (e : Evidence n) (x : Fin n → Bool) : Prop :=
  ∀ i b, e i = some b → x i = b

/-- The actual answer to “are the endpoint episodes distinct?” -/
def distinct (x : Fin n → Bool) : Bool := decide (∃ i, x i = false)

/-- The decision uses observations alone. A missing reading need not
prevent a decision if another reading already shows a break. -/
def assess (e : Evidence n) : Option Bool :=
  if ∃ i, e i = some false then some true
  else if ∀ i, e i = some true then some false else none

/-- The additional report of pain takes precedence at its slot only.
Withdrawing it restores the older observations e. -/
def overlay (e : Evidence n) (i : Fin n) : Evidence n :=
  Function.update e i (some true)

/-- The finite test decides exactly what all compatible traces settle. -/
def EvidenceTest : Prop :=
  ∀ (n : Nat) (e : Evidence n),
    (∀ b, assess e = some b ↔ ∀ x, Fits e x → distinct x = b) ∧
    (assess e = none ↔ ∃ x y, Fits e x ∧ Fits e y ∧ distinct x ≠ distinct y)

/-- One subject and question. Time false precedes time true.
Endorsements are supplied independently of the outputs of the test. -/
def Revises (x : Fin n → Bool) (endorses : Bool → Bool → Prop) : Prop :=
  SameMatterRevision (fun t u => t = false ∧ u = true) (fun _ => ())
    (fun (_ : Unit) => endorses) (fun b _ => distinct x = b)
    () false true false true

/-- Start with a verdict of one episode. What changes on withdrawal?
Only the last clause supposes actual endorsements track the two verdicts. -/
def Withdrawal : Prop :=
  ∀ (n : Nat) (e : Evidence n) (i : Fin n), assess (overlay e i) = some false →
    assess e = (e i).map Bool.not ∧
    ∀ (x : Fin n → Bool) (endorses : Bool → Bool → Prop),
      (∀ b, endorses b false ↔ assess (overlay e i) = some b) →
      (∀ b, endorses b true ↔ assess e = some b) →
      (Revises x endorses ↔ e i = some false ∧ distinct x = true)

/-- Label the second endpoint separately just when a break was found. -/
def number (apart : Bool) (j : Nat) : Nat := if apart then j else 0

def sample (apart : Bool) : History :=
  [.inl 0, .inr (number apart 0), .inr (number apart 1)]

def signal (e : Evidence n) : Option Bool :=
  (assess e).map (fun apart => preferOmission (sample apart))

/-- Even with complete older readings, the visible overlay cannot classify
the correct decision after withdrawal. The full record can. The two derived
maps are compared on descriptions
in the sense tested by SameBehaviour (agreement on all histories). -/
def DecisionTest : Prop :=
  (∀ (n : Nat) (e : Evidence n), signal e = assess e) ∧
  (∀ (n : Nat) (i : Fin n),
    (∀ x : Fin n → Bool, signal (some ∘ x) = some (distinct x)) ∧
    ¬ AdmitsCriterion (fun x : Fin n → Bool => overlay (some ∘ x) i)
      (fun x => distinct x = true)) ∧
  ∀ b c, SameBehaviour (interpret id (number b)) (interpret id (number c)) ↔ b = c

end TruthCore.Explanation.EpisodeCorrection
