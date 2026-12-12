module

public import TruthCore.Causality.RootIndividuation

/-! Analyst comparison of the acts realized in two worlds. The respect
domain is fixed. No individuals are assumed to exist at both worlds. -/

@[expose] public section
namespace TruthCore.Causality.RootRange
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootIndividuation (Matches Separates)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Case.Catholicism (IsPerfect)

variable {W B P R : Type}
local notation "Acts" => TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4.Profile

/-- Only one perfect witness is needed at each successor. -/
def Coverage (m : Profile W B) (w : W) (p : W → Acts B P R) : Prop :=
  (∀ x, ActualRoot m w x → IsPerfect (p w).InAct x) ∧
  ∀ v, m.ontic.frame.access w v → ∃ y, ActualRoot m v y ∧ IsPerfect (p v).InAct y

/-- Only at roots. Having an act is evaluated locally, whereas the
proposed content of an essence is independent of the world. -/
def Reflects (m : Profile W B) (w : W) (p : W → Acts B P R)
    (nature : B → P) (content : P → R → Prop) : Prop :=
  ∀ v, v = w ∨ m.ontic.frame.access w v → ∀ y, ActualRoot m v y →
    ∀ r, content (nature y) r ↔ (p v).InAct y r

def SameRange (m : Profile W B) (w : W) (p : W → Acts B P R) : Prop :=
  ∀ v, m.ontic.frame.access w v → ∀ r,
    (∃ x, (p w).InAct x r) ↔ ∃ y, (p v).InAct y r

/-- No common witness or uniqueness assumption in the reverse test.
Perfection is required of every matching root there. -/
def Reverse : Prop :=
  ∀ {W B P R : Type} (m : Profile W B) (w : W) (p : W → Acts B P R)
    (nature : B → P) (content : P → R → Prop),
    (∃ x, ActualRoot m w x ∧ IsPerfect (p w).InAct x) →
    (∀ v, m.ontic.frame.access w v → ∀ y, ActualRoot m v y → IsPerfect (p v).InAct y) →
    Reflects m w p nature content → Matches m w nature content → SameRange m w p

namespace Control
open TruthCore.Causality.RetainedGround.Model (swap)

def feature (fixed : Bool) (x r : Bool) : Prop := r = false ∨ fixed = true ∨ x = false

def scene (fixed v : Bool) : Acts Bool Bool Bool where
  InAct := fun x r => v = x ∧ feature fixed x r
  CausesIn := fun _ _ _ => False
  esse := false
  essenceOf := id
  esseOf := id
  essentialPrinciplesAloneSufficeForEsse := fun _ => False

def Tests : Prop :=
  (∀ b, Coverage swap false (scene b) ∧ Reflects swap false (scene b) id (feature b)) ∧
  (SameRange swap false (scene true) ∧ Matches swap false id (feature true) ∧
    ¬ Separates swap false id (feature true)) ∧
  (¬ SameRange swap false (scene false) ∧ ¬ Matches swap false id (feature false) ∧
    Separates swap false id (feature false)) ∧
  ¬ NecessaryActualRootAt swap false
end Control
end TruthCore.Causality.RootRange
