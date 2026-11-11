module

public import TruthCore.Comparison.MoralError

/-! Analyst scope controls for #390. Aptness predicates are supplied separately;
no collapse, robust-to-minimal bridge, or historical theory application is assumed.
These tests address the answer-map bridge, not the truth of a moral premise. -/
@[expose] public section
namespace TruthCore.Metaethics.MoralErrorScope
open TruthCore.Comparison.MoralError

def RobustDenial (s : Sig) : Prop :=
  ∀ φ, s.Moral φ → ¬ s.RobustlyTruthApt φ

def MinimalDenial (s : Sig) : Prop :=
  ∀ φ, s.Moral φ → ¬ s.MinimallyTruthApt φ

def NoMinimalError (s : Sig) : Prop :=
  NoMoralError s.Accepts s.Moral s.MinimallyTruthApt s.Holds

def NoRobustError (s : Sig) : Prop :=
  NoMoralError s.Accepts s.Moral s.RobustlyTruthApt s.Holds

/-- One moral sentence and an accepting agent; false at the supplied valuation.
The Boolean flags vary only the two aptitude predicates. -/
def profile (minimal robust : Bool) : Sig where
  Agent := Unit
  Sentence := Unit
  Moral := fun _ => True
  MinimallyTruthApt := fun _ => minimal = true
  RobustlyTruthApt := fun _ => robust = true
  Holds := fun _ => False
  Accepts := fun _ _ => True
  Rejects := fun _ _ => False

/-- Both denial-to-no-error implications, plus two explicit scope controls.
The QR-compatible profile has minimal error despite robust denial; the strict
profile denies both aptitudes. These are interpretations, not author claims. -/
def Controls : Prop :=
  (∀ s, RobustDenial s → NoRobustError s) ∧
  (∀ s, MinimalDenial s → NoMinimalError s) ∧
  (QuasiRealist (profile true false) ∧
    RobustDenial (profile true false) ∧
    NoRobustError (profile true false) ∧
    MoralErrorOccurs (profile true false) ∧
    ¬ NoMinimalError (profile true false)) ∧
  (MinimalDenial (profile false false) ∧
    RobustDenial (profile false false) ∧
    NoMinimalError (profile false false))
end TruthCore.Metaethics.MoralErrorScope
