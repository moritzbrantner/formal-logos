import TruthCore.Causality.ConstitutiveSupply
import TruthCore.Results.Aquinas.DeEnte.ClosedEsseSource.Solution
import TruthCore.Causality.DeiFiliusUnifiedRoute

/-! # A selected recipient in the fixed actual esse order (#1724)

Worked reuse of the mixed supply and De ente interfaces. `h` presents
the sufficient alternatives admitted into the account under examination.
The stop criterion is stated in the full `ActualEsseCause` relation via
non-reception, independently of which records are in `h`. No particular
recipient or stop in reality is asserted. Analyst formulation.
-/

namespace TruthCore.Scratch.MixedEsseApplication

open TruthCore.Causality.ConstitutiveSupply (rootAccessOfMappedFullSupply)
open TruthCore.Causality.DeiFiliusUnifiedRoute (CausedEsseIsReceived)
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Explanation.ExplanatoryClosure (FullSupply)
open TruthCore.Latin.Aquinas.DeEnte (ActualEsseCause DistinctEsseHasOtherActualCause)
open TruthCore.Latin.Aquinas.DeEnte.ClosedEsseSource (esseCauseGraph)
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Results.Aquinas.DeEnte.ClosedEsseSource (sourceOfAccess)

/-- Project one sufficient mixed account into the full esse relation. A
mapped contributor proves both actuality guards for that existence group.
Only the selected account's stops require evidence of non-reception. -/
theorem selectedEsseSource {B P R E G : Type} (p : Profile B P R)
    (h : Groups (Sum B E) G) (stop : B → Prop) (bearer : E → B) (x : B)
    (Received : B → P → Prop)
    (caused : CausedEsseIsReceived p.CausesIn p.esse Received)
    (hStop : ∀ b, stop b → p.InAct b p.esse ∧ ∀ z, ¬ Received b z)
    (hAct : ∀ g a, h.admitted g → h.effect g = .inr a →
      Sum.inl (bearer a) ∈ h.members g)
    (hGive : ∀ g b, h.admitted g → h.effect g = .inl b →
      ∃ a : E, Sum.inr a ∈ h.contributors g ∧ ActualEsseCause p (bearer a) b)
    (hOther : DistinctEsseHasOtherActualCause p) (em : ExcludedMiddle)
    (hs : FullSupply h (Sum.elim stop (fun _ => False)) (.inl x)) :
    ∃ n, p.InAct n p.esse ∧ p.esseOf n = p.essenceOf n ∧
      (∀ c, ¬ ActualEsseCause p c n) ∧
      (n = x ∨ Relation.TransGen (ActualEsseCause p) n x) := by
  apply sourceOfAccess p hOther em
  refine rootAccessOfMappedFullSupply (esseCauseGraph p) () h
    (Sum.elim stop (fun _ => False)) bearer x ?_ (fun _ a => a) ?_ hAct ?_ em hs
  · intro b hb
    obtain ⟨actual, notReceived⟩ := hStop b hb
    refine ⟨⟨actual, actual⟩, ?_⟩
    intro c ground
    have edge : ActualEsseCause p c b := ground.2.2
    obtain ⟨z, receipt⟩ := caused c b edge.1 edge.2.2.2
    exact notReceived z receipt
  · intro g b hg he
    obtain ⟨a, _, edge⟩ := hGive g b hg he
    exact ⟨edge.2.2.1, edge.2.2.1⟩
  · intro g b hg he
    obtain ⟨a, member, edge⟩ := hGive g b hg he
    exact ⟨a, member, edge.2.1, edge.2.1, edge⟩

end TruthCore.Scratch.MixedEsseApplication
