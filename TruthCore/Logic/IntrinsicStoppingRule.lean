module

public import TruthCore.Explanation.IntrinsicReasonBoundary
public import TruthCore.Results.Causality.BorrowedFullGround.Solution
public import TruthCore.Results.Explanation.ActualExistenceAdequacy.Solution
public import TruthCore.Results.Logic.StoppingRuleDominance.Solution

/-! # The intrinsic stopping rule on a fixed foundation (#2315)

Analyst application, attribution deferred. Keep the #2331 arena, its contingent
question `q`, the sole offered posit `np`, and both warrant parameters fixed.
The auxiliary #2316 presentation interprets `a` as the same candidate's existence
fact. The auxiliary #750 valuation interprets `target` as that fact and `reason`
as the proposed obtaining ground input. These are stipulated correspondences
for a structural application over `Foundations.arena`'s empty bearer domain.

The proposed exemption asks for a nonempty strict full ground. Every member
must carry the assigned nature tag of this bearer and pass #750's evidence-class
separation test. The nature assignment and its interpretation as a real proper
nature require distinct warrant. The evidence-class test concerns propositional
entailment in a finite language. Faithful application of that test and the
strict full-ground presentation requires separate warrant.
-/

@[expose] public section

namespace TruthCore.Logic.IntrinsicStoppingRule

open TruthCore.Causality.BorrowedFullGround (StrictStop BorrowedRegion entryOfStrictFull fullRecords)
open TruthCore.Causality.BorrowedRegionEntry (Entry)
open TruthCore.Causality.BorrowedFullGround.Control (Label indirect indirectRepaired)
open TruthCore.Explanation.ActualExistenceAdequacy (Valuation VerificationIndependent eval)
open TruthCore.Explanation.ExplanatoryClosure (allMembers)
open TruthCore.Logic.ParetoDominance (StrictlyDominates)
open TruthCore.Logic.StoppingRuleDominance
open TruthCore.Logic.StoppingRuleDominance.Foundations
open TruthCore.Modern.Fine.PureLogicOfGround

open TruthCore.Results.Causality.BorrowedFullGround.Control (indirectControl indirectRepairedControl)
open TruthCore.Results.Logic.StoppingRuleDominance.Detail (part1 part2 part3 part4)

section

variable {Atom Being Feature Structure : Type}

/-- The atom carries the selected bearer's assigned nature tag, and its content
passes #750's finite evidence-class separation test. The intended application
would interpret the tag as an obtaining proper-nature fact of that bearer. -/
def natureInput (describe : Atom → TruthCore.Explanation.IntrinsicReasonBoundary.Item Being Feature Structure) (bearer : Being)
    (content : Atom → Valuation → Prop) (f : Atom) : Prop :=
  (∃ feature, describe f = .inr (.nature bearer feature)) ∧ VerificationIndependent (content f)

/-- The selected strict full ground retains every member, with a nonempty
antecedent. Necessity of the target does not occur in the test. -/
def StrictNatureGround (S : Set (Sequent Atom)) (target : Atom)
    (describe : Atom → TruthCore.Explanation.IntrinsicReasonBoundary.Item Being Feature Structure) (bearer : Being)
    (content : Atom → Valuation → Prop) : Prop :=
  Consistent S ∧ ∃ Δ : Set Atom, Δ.Nonempty ∧
    (∀ f ∈ Δ, natureInput describe bearer content f) ∧ Derivable S (.strictFull Δ target)

/-- A successful application must pass the existing independent-entry test
with the very same input filter. The converse is not supplied by that test. -/
theorem entry_of_strictNatureGround {S : Set (Sequent Atom)} {target : Atom}
    {describe : Atom → TruthCore.Explanation.IntrinsicReasonBoundary.Item Being Feature Structure} {bearer : Being}
    {content : Atom → Valuation → Prop} (h : StrictNatureGround S target describe bearer content) :
    ∃ d, Entry
      (allMembers (fullRecords S))
      (StrictStop S (natureInput describe bearer content) target) (BorrowedRegion S target) d ∧
      Derivable S (.weakPartial d target) := by
  obtain ⟨hc, Δ, _, hInput, hd⟩ := h
  exact entryOfStrictFull hc (natureInput describe bearer content) target ⟨Δ, hInput, hd⟩

end

/-- This application certifies an exemption for the one posit under test. -/
def selectedRule (test : Prop) : StopRule Item := intrinsicOnly (fun r => r = .np ∧ test)

def selectedFamily (test : Prop) : Set (StopRule Item) := {rule1, selectedRule test, rule3}

private theorem profile_agrees {R S : StopRule Item} {T : Set Item}
    (h : ∀ r ∈ T, R T r ↔ S T r) : prof R T = prof S T := by
  have unresolved : unresolvedBy arena 0 anyFact R T = unresolvedBy arena 0 anyFact S T := by
    ext r
    constructor <;> rintro ⟨hr, hStop, hNo⟩
    · exact ⟨hr, fun hs => hStop ((h r hr).mpr hs), hNo⟩
    · exact ⟨hr, fun hs => hStop ((h r hr).mp hs), hNo⟩
  simp only [prof, profileBy, unresolved]

/-- In the original comparison, passing this one test is exactly what makes the
fixed singleton dominate declining under all three rules. -/
theorem dominates_iff (test : Prop) :
    DominatesUnderAll arena 0 anyFact anyFact (selectedFamily test) Q {Item.np} ∅ ↔ test := by
  have empty_agrees (rule : StopRule Item) : prof (selectedRule test) ∅ = prof rule ∅ :=
    profile_agrees (by simp)
  constructor
  · intro h
    by_contra ht
    have agrees : prof (selectedRule test) {Item.np} = prof rule2none {Item.np} :=
      profile_agrees (by simp [selectedRule, intrinsicOnly, rule2none, noIntrinsic, ht])
    have dominates := h (selectedRule test) (Or.inr (Or.inl rfl))
    change StrictlyDominates (prof (selectedRule test) {Item.np})
      (prof (selectedRule test) ∅) at dominates
    rw [agrees, empty_agrees rule2none] at dominates
    exact part2.2.2.2 dominates.1
  · intro ht
    rintro rule (rfl | rfl | rfl)
    · exact part1.2.1
    · have agrees : prof (selectedRule test) {Item.np} = prof rule2nec {Item.np} :=
        profile_agrees (by
          rintro r hr
          obtain rfl := Set.mem_singleton_iff.mp hr
          simp [selectedRule, intrinsicOnly, rule2nec, necessaryIntrinsic, ht])
      change StrictlyDominates (prof (selectedRule test) {Item.np}) (prof (selectedRule test) ∅)
      rw [agrees, empty_agrees rule2nec]
      exact part3.2
    · exact part4.2.2.1

/-- `true` is the candidate bearer. Only `f` carries a nature tag, with its
bearer explicitly supplied. The remaining labels carry existence-fact tags. -/
def ingredient (source : Bool) (fact : Label) :
    TruthCore.Explanation.IntrinsicReasonBoundary.Item Bool Unit Unit :=
  if fact = .f then .inr (.nature source ()) else .inl (.fact true)

def groundEvidence (S : Set (Sequent Label)) (source : Bool)
    (content : Valuation → Prop) : Prop :=
  StrictNatureGround S Label.a (ingredient source) true (fun _ => content)

/-- One successful variant and three omission controls. Removing only the
independent supply record preserves the candidate content and tag. Assigning
`f` the other bearer's nature tag preserves strict full supply and evidence-class
separation. Using the target assertion as the proposed input content preserves
strict full supply and the nature tag. All three omissions leave the necessary
posit open under Rule 2 and remove dominance over declining across the family. -/
theorem comparison :
    let dominates := fun S source content =>
      DominatesUnderAll arena 0 anyFact anyFact
        (selectedFamily (groundEvidence S source content)) Q {Item.np} ∅
    dominates indirectRepaired true (eval · .reason) ∧
    ¬ dominates indirect true (eval · .reason) ∧
    ¬ dominates indirectRepaired false (eval · .reason) ∧
    ¬ dominates indirectRepaired true (eval · .target) := by
  dsimp only
  simp only [dominates_iff]
  have independent := TruthCore.Results.Explanation.ActualExistenceAdequacy.comparison.2.2.2.2.1
  have copied := TruthCore.Results.Explanation.ActualExistenceAdequacy.comparison.2.2.2.2.2.1
  refine ⟨⟨indirectRepairedControl.1, {Label.f}, ⟨Label.f, rfl⟩, ?_,
      indirectRepairedControl.2⟩, ?_, ?_, ?_⟩
  · intro fact hFact
    rcases Set.mem_singleton_iff.mp hFact with rfl
    exact ⟨⟨(), rfl⟩, independent⟩
  · rintro ⟨_, Δ, _, _, hGround⟩
    exact indirectControl.2.2.2 ⟨Δ, hGround⟩
  · rintro ⟨_, Δ, ⟨fact, hFact⟩, hInput, _⟩
    obtain ⟨⟨feature, hFeature⟩, _⟩ := hInput fact hFact
    by_cases h : fact = .f <;> simp [ingredient, h] at hFeature
  · rintro ⟨_, Δ, ⟨fact, hFact⟩, hInput, _⟩
    exact copied (hInput fact hFact).2

end TruthCore.Logic.IntrinsicStoppingRule
