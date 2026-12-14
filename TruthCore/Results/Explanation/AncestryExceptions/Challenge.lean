import TruthCore.Explanation.AncestryExceptions
import TruthCore.Results.Causality.SourceForest.Solution
import TruthCore.Results.Explanation.AncestryEvidence.Solution
import TruthCore.Results.Explanation.ExistenceDesignation.Solution
import TruthCore.Results.Explanation.InquiryPresence.Solution
import TruthCore.Results.Explanation.LocalDescent.Solution

namespace TruthCore.Results.Explanation.AncestryExceptions

open TruthCore.Causality.BruteFoundationBoundary (Profile NecessaryConcreteAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.SourceForest
open TruthCore.Causality (FiniteCausalPath)
open TruthCore.Explanation.AbstractValueFoundation (arenaOn SomeContingentExistenceAt)
open TruthCore.Explanation.AncestryEvidence (Covered OneBrute)
open TruthCore.Explanation.AncestryExceptions
open TruthCore.Explanation.AncestryExceptions.Model
open TruthCore.Explanation.ContributionDescent
open TruthCore.Explanation.ExistenceAncestry
open TruthCore.Explanation.ExistenceDesignation (SoundAt)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Explanation.LocalDescent (Earlier)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.ProducerRoot (NecessarySupportHasReasonPath)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic.Regress (Graph)

theorem ofUniversal {W B F : Type} (m : Profile W B)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (w : W) (P : Set (Set B))
    (ha : ContingentExistenceHasAncestor m h e r w) :
    Limited (arenaOn m h e r) w m.concrete P := by
  sorry

theorem ordinary {W B F : Type} (A : Arena W B F) (w : W) (c : B → Prop) (P : Set (Set B))
    (hr : Resilient A w c P) : DeterminationAt A w c := by
  sorry

theorem fromPresence {W B F : Type} (m : Profile W B)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (w : W) (P : Set (Set B))
    (hp : InhabitedConcreteAt m.ontic m.concrete w) (hem : ExcludedMiddle)
    (hc : Coherent (arenaOn m h e r))
    (hl : Limited (arenaOn m h e r) w m.concrete P)
    (hr : Resilient (arenaOn m h e r) w m.concrete P) :
    NecessaryConcreteAt m w := by
  sorry

theorem root {W B F : Type} (m : Profile W B)
    (h : W → F → Prop) (e : B → F) (r : W → F → F → Prop) (w : W) (P : Set (Set B))
    (hs : SoundAt (arenaOn m h e r) w)
    (hl : Limited (arenaOn m h e r) w m.concrete P)
    (hr : Resilient (arenaOn m h e r) w m.concrete P)
    (hi : SomeContingentExistenceAt (arenaOn m h e r) w)
    (hg : NecessarySupportHasReasonPath m w e r) :
    NecessaryActualRootAt m w := by
  sorry

theorem regional : RegionalTest := by
  sorry

theorem controls : Controls := by
  sorry

theorem assessment : Assessment := by
  sorry

end TruthCore.Results.Explanation.AncestryExceptions
