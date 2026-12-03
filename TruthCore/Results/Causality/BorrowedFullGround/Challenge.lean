import TruthCore.Causality.BorrowedFullGround
import TruthCore.Results.Modern.Fine.InfiniteDescent.Solution

namespace TruthCore.Results.Causality.BorrowedFullGround

open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply Trap)
open TruthCore.Causality.BorrowedRegionEntry
open TruthCore.Causality.BorrowedFullGround
open TruthCore.Causality.ProductiveDeletion (withoutInputs)
open TruthCore.Explanation.ExplanatoryClosure (allMembers FullSupply)
open TruthCore.Results.Causality.DerivativeJointPower (trap_obstruction)
open TruthCore.Results.Modern.Fine.StrictGroundAcyclic (strictIrrefl)
open TruthCore.Results.Modern.Fine.InfiniteDescent (HoldsAtRank holdsAtRank_of_derivable)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessarySupportCoverage (NoNecessaryConcreteSelfSupport)
open TruthCore.Explanation.ExistenceIngredient (Fact positive)

/-- Borrowed strict input. At a necessary self-edge the selected supporting
fact strictly grounds the bearer's positive existence while that existence
weakly grounds it; PLG transitivity `(≼/≺)` then makes the existence a strict
ground of itself, which a consistent presentation excludes. -/
theorem selfSupportBanOfBorrowedSource {W B O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (source : W → B → Fact B O)
    (hCons : PresentationsConsistent S)
    (hStrict : SelfEdgeSourceStrict m w S source)
    (hBorrow : SelfEdgeSourceBorrows m w S source) :
    NoNecessaryConcreteSelfSupport m w := by
  sorry

/-- Borrowed region. At a necessary self-edge the presentation derives a
strict full ground of the bearer's positive existence from admissible inputs,
but the facts obtaining partly in virtue of that existence have no independent
entry. By the full-supply characterization and the first-entry lemma, a strict
full ground needs such an entry; so no such self-edge exists. -/
theorem selfSupportBanOfBorrowedRegion {W B O : Type} (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (I : W → Fact B O → Prop)
    (hCons : PresentationsConsistent S)
    (hFull : SelfEdgeStrictFullGround m w S I)
    (hNoEntry : SelfEdgeNoIndependentEntry m w S I) :
    NoNecessaryConcreteSelfSupport m w := by
  sorry

/-- Companion: in the generic `Supply` calculus a fixed region can lack an
independent entry without being a trap (the converse direction is
`noEntryOfTrap`). -/
theorem noEntryControl : Control.NoEntryControl := by
  sorry

namespace Control

open TruthCore.Causality.BorrowedFullGround.Control
open Label

end Control

/-- The matched mixed, repaired, indirect and entry-only controls. -/
theorem controls : Control.Controls := by
  sorry

end TruthCore.Results.Causality.BorrowedFullGround
