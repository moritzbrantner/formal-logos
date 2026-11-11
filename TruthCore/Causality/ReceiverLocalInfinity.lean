module

public import TruthCore.Causality.EsseReceptionDefinitionFork
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article1

/-! Receiver-local scope of the self-potency exclusion used by the infinity
argument. Analyst formulation, attribution deferred. All relations retain their
existing meanings; this is a restriction of an open law, not a new sense.
No applicability of receptive potency to PureAct's Being/Respect predicate or
to real composition is built in. -/

@[expose] public section
namespace TruthCore.Causality.ReceiverLocalInfinity
open TruthCore.Causality.EsseReception
open TruthCore.Causality.EsseReceptionDefinitionFork
open TruthCore.Latin.Aquinas.DeEnte
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.InfinityReception

/-- OPEN: only a principle actually receiving the esse of an identity bearer
is excluded from receptive potency to itself. No constraint on other principles,
no existence claim and no assertion of infinity is included. -/
def NoSelfPotencyAtIdentityReceivers (f : Frame)
    (R : f.Principle → f.Principle → Prop) : Prop :=
  ∀ x r, f.esseOf x = f.essenceOf x → f.Received f.selected x r → ¬ R r r

namespace Control
/-- Identity bearer true is unreceived. Nonidentity bearer false has actual
reception at false. Self-potency occurs at true, outside the receiver scope. -/
def strictFrame : Frame where
  Being := Bool
  Principle := Bool
  State := Unit
  selected := ()
  human := true
  soulOf := id
  bodyOf := id
  essenceOf := id
  esseOf := fun _ => true
  communicatedAct := true
  Unites := fun _ _ _ _ => False
  Communicates := fun _ _ _ _ => False
  Received := fun _ x r => x = false ∧ r = false
  Eligible := fun _ _ => False

def potency (_ a : Bool) : Prop := a = true

def limited (x : Bool) : Prop := x = false

def infinite (x : Bool) : Prop := x = true

/-- A structural surrogate with no link between received esse, the legacy
Being/Respect potency, and composition. It does not claim real subsistence or
metaphysical possibility. -/
def gapFrame : Frame where
  Being := Unit
  Principle := Unit
  State := Unit
  selected := ()
  human := ()
  soulOf := id
  bodyOf := id
  essenceOf := id
  esseOf := id
  communicatedAct := ()
  Unites := fun _ _ _ _ => False
  Communicates := fun _ _ _ _ => False
  Received := fun _ _ _ => True
  Eligible := fun _ _ => False

/-- Exact fixed interpretations: strict weakening with an identity bearer and
an actual received nonidentity esse; then failure of the old target despite
legacy pure act and no composition when their applicability bridges are absent.
The last two predicates are independent assignments, not interpretations of
actualized receptive constitution. -/
def Certificate : Prop :=
  (NoSelfPotencyAtIdentityReceivers strictFrame potency ∧
   ¬ NothingInReceptivePotencyToItself potency ∧
   EsseLimitedOnlyThroughReceptionReading limited (strictFrame.Received ()) ∧
   IdentityScopedOwnEssence strictFrame ∧
   ReceiverInPotencyToReceivedEsseReading strictFrame.esseOf
     (strictFrame.Received ()) potency ∧
   UnlimitedEsseIsInfiniteReading limited infinite ∧
   (∃ x, strictFrame.esseOf x = strictFrame.essenceOf x) ∧
   (∃ x r, strictFrame.esseOf x ≠ strictFrame.essenceOf x ∧
     strictFrame.Received () x r ∧ limited x ∧ ¬ infinite x)) ∧
  (EsseLimitedOnlyThroughReceptionReading (fun _ : Unit => True) (gapFrame.Received ()) ∧
   IdentityScopedOwnEssence gapFrame ∧
   ReceiverInPotencyToReceivedEsseReading gapFrame.esseOf
     (gapFrame.Received ()) (fun _ _ => True) ∧
   UnlimitedEsseIsInfiniteReading (fun _ : Unit => True) (fun _ => False) ∧
   PureAct (fun (_ : Unit) (_ : Unit) => False) () ∧
   ¬ (fun _ : Unit => False) () ∧
   ¬ NoSelfPotencyAtIdentityReceivers gapFrame (fun _ _ => True) ∧
   ¬ SubsistentBeingIsInfiniteReading gapFrame.essenceOf gapFrame.esseOf (fun _ => False))
end Control
end TruthCore.Causality.ReceiverLocalInfinity
