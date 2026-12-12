module

public import TruthCore.Explanation.EpisodeCorrection
public import TruthCore.Explanation.InquiryPresence
public import TruthCore.Logic.NamingAssent
public import TruthCore.Logic.DetectorReturn

/-! Analyst comparison for #143. Attribution deferred. The whole program is
an open interpretation of a bearer. In particular supplying a procedure
does not assign that procedure to the supplier as its own organization. -/

@[expose] public section
namespace TruthCore.Logic.CorrectionSubject

open TruthCore.Alternatives.ChineseRoom
open TruthCore.Explanation.EpisodeCorrection
open TruthCore.Explanation.InquiryPresence
open TruthCore.Case.Catholicism
open TruthCore.Causality.RootPositiveIntellectWillControl (profile component matterForm)
open NamingAssent.Control (mind rich events admissible)

/-- All states can be reached and distinct states differ on at least one
continuation. No finiteness restriction. -/
def Reduced {α : Type} (P : Program α) : Prop :=
  Function.Surjective P.dfa.eval ∧ Function.Injective P.dfa.acceptsFrom

/-- A proposed way to recognize the same operation, conditional on the
existing computational criterion for intrinsic understanding. -/
def Transfer : Prop :=
  ∀ (B α C K E : Type) (F : Frame B α C K E) (x y : B),
    Reduced (F.org x) → Reduced (F.org y) → SameBehaviour (F.org x) (F.org y) →
    SameProgram (F.org x) (F.org y) ∧
    (ProgramFixesUnderstanding F → ∀ c, UnderstandsIntrinsically F y c →
      UnderstandsIntrinsically F x c)

/-- A new case supplies the earlier reading b behind a contrary or
confirming report of pain. Withdrawal (none) reveals that reading.
States are no evidence of a break, a masked break and a revealed break.
Acceptance reports distinct episodes. Repeated withdrawal has no effect. -/
def procedure : Program (Option Bool) :=
  ⟨Option Bool, ⟨fun s a => match a with
    | some true => none
    | some false => some false
    | none => s.map (fun _ => true), none, {some true}⟩⟩

def reports (P : Program (Option Bool)) (b t : Bool) : Prop :=
  (if t then [some b, none] else [some b]) ∈ P.dfa.accepts

/-- In this test the recipient endorses exactly the reported verdict.
This assumption about the recipient makes no such assignment to the source. -/
def endorsement (P : Program (Option Bool)) (b j t : Bool) : Prop :=
  j = true ↔ reports P b t

def idle : Program (Option Bool) := ⟨Unit, ⟨fun _ _ => (), (), ∅⟩⟩

/-- Unit denotes the reason at issue, that the restored report of relief
supports separating the episodes. The three power profiles distinguish
the material producer, the source, and the remaining two individuals.
Only the producer has the selected brain-like powers. The unused history
and realization fields play no part in either criterion. -/
def trial (runs b : Bool) : Frame TransferRole (Option Bool) Unit (Option Bool) Unit where
  org := fun x => if x = .producer ∨ (runs = true ∧ x = .source) then procedure else idle
  power := fun x => if x = .producer then some true else if x = .source then some false else none
  func := fun _ => ()
  realizedIn := fun _ _ => False
  Understands := fun x _ => mind b x

def functional (b : Bool) := ProgramFixesUnderstanding (trial true b)
def biological (b : Bool) :=
  CausalPowersFixUnderstanding (trial true b) ∧
  CausalPowerExclusion (trial true b) (· = some true) (mind b) matterForm component

def Checks : Prop :=
  Reduced procedure ∧
  (∀ (runs b : Bool),
    let F := trial runs b
    profile.CausesIn .source .producer profile.esse ∧
    profile.CausesIn .source .producer true ∧
    UnderstandsIntrinsically F .producer () ∧
    (∀ x c, UnderstandsIntrinsically F x c → mind b x) ∧
    CausalPowersFixUnderstanding F ∧
    ∀ (n : Nat) (e : Evidence n) (i : Fin n) (old : Bool) (x : Fin n → Bool),
      assess (overlay e i) = some false → e i = some old →
      (Revises x (endorsement (F.org .producer) old) ↔ old = false ∧ distinct x = true)) ∧
  (Static ((trial false false).org .source) ∧ ProgramFixesUnderstanding (trial false false) ∧
    ¬ UnderstandsIntrinsically (trial false false) .source ()) ∧
  ∀ b, SameBehaviour ((trial true b).org .source) ((trial true b).org .producer) ∧
    (functional b ↔ b = true) ∧ (biological b ↔ b = false)

/-- Strict minimax using the same loss order as DetectorReturn.Best,
with an arbitrary live set instead of the detector's modal condition. -/
def Best (S : Set Bool) (a : Option Bool) : Prop :=
  ∀ d, d ≠ a → ∃ j ∈ S, ∀ i ∈ S, DetectorReturn.loss i a < DetectorReturn.loss j d

/-- These decisions concern the particular two interpretations. Which
ones to retain depends on the evidence for the criteria themselves. -/
def Decisions : Prop :=
  ∀ N : Bool → TransferRole → Prop, (∀ b, admissible (mind b) (mind b) (N b)) →
    let p := fun b => GodExists (N b)
    (∀ b, (p b ↔ UnderstandsIntrinsically (trial true b) .source ()) ∧
      (p b ↔ rich (mind b) (mind b)) ∧ (p b ↔ b ∈ events N 10) ∧ (p b ↔ b = true)) ∧
    AssentRequired {b | functional b} p ∧ Best {b | functional b} (some true) ∧
    AssentRequired {b | biological b} (fun b => ¬ p b) ∧ Best {b | biological b} (some false) ∧
    (∀ a, Permitted Set.univ p a) ∧ Best Set.univ none

end TruthCore.Logic.CorrectionSubject
