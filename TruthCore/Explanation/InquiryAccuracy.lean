module

public import TruthCore.Logic.ParetoDominance

/-! The two-aim rule from the inquiry comparison. A profile describes
success conditional on truth, independently of access to a proof. -/
@[expose] public section

namespace TruthCore.Explanation.InquiryPresence
open TruthCore.Logic.ParetoDominance (CertifiedDominated)

/-- Two aims on one question. At false, avoid error. At true, give a
correct answer. Suspension satisfies just the first aim. For a definite
answer the aims coincide, with ordinary classical truth conditions. -/
def accuracy (p : Prop) : Option Bool → Bool → Prop
  | none => fun i => i = false
  | some true => fun _ => p
  | some false => fun _ => ¬ p

/-- All three answers are available. Reject an answer if some fixed
alternative strictly dominates it at every assessment left live. -/
def Permitted {S : Type} (live : Set S) (p : S → Prop) (a : Option Bool) : Prop :=
  ¬ CertifiedDominated live (fun s => accuracy (p s)) Set.univ a

def AssentRequired {S : Type} (live : Set S) (p : S → Prop) : Prop :=
  ∀ a, Permitted live p a ↔ a = some true

end TruthCore.Explanation.InquiryPresence
