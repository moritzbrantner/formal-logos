import TruthCore.Causality.MaximumCausation
import TruthCore.Causality.MathlibBridges
import TruthCore.Results.Causality.SourceWitness.Solution
import TruthCore.Results.Causality.Q44SourceSupply.Solution
import TruthCore.Results.Causality.SpineRivalsRootEsse.Solution

namespace TruthCore.Results.Causality.MaximumCausation
open TruthCore.Causality.MaximumCausation
open TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question3.Article4 (Profile)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Latin.Aquinas.DeEnte (ActualEsseCause)
open TruthCore.Case.Catholicism
open TruthCore.Causality.SourceForest (WeaklyConnected UpstreamConfluent)
open TruthCore.Causality.LocalSourceConfluence (LocalForksJoin)
open TruthCore.Causality.Q44SourceSupply (ActualEsseCauseComposes)

theorem universal {B P R : Type} (p : Profile B P R) (MoreIn : R → B → B → Prop)
    (hExclusion : MaximumHasNoDistinctEsseCause p.InAct MoreIn p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hFork : LocalForksJoin (graph p)) :
    MaximumInBeingCausesAllBeingsReading p.InAct MoreIn p.CausesIn p.esse := by
  sorry

open TruthCore.Causality.RootPositiveIntellectWillControl (profile)
open TruthCore.Causality.SpineRivalsRootEsse (SomeMaximumLeavesBeingToAnother)
open TruthCore.Causality.MaximumCausation.Control
attribute [local instance] transferFourForallDecidable

theorem sharedEffect {B P R : Type} (p : Profile B P R) (MoreIn : R → B → B → Prop)
    (hExclusion : MaximumHasNoDistinctEsseCause p.InAct MoreIn p.CausesIn p.esse)
    (hCompose : ActualEsseCauseComposes p)
    (hConnect : WeaklyConnected (graph p))
    (hRival : SomeMaximumLeavesBeingToAnother p.InAct MoreIn p.CausesIn p.esse) :
    SeparateSuppliers p MoreIn := by
  sorry

theorem tests : Control.Tests := by
  sorry

end TruthCore.Results.Causality.MaximumCausation
