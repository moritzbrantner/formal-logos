module

public import TruthCore.Causality.NonnecessaryRootContingency

@[expose] public section

namespace TruthCore.Results.Causality.NonnecessaryRootContingency

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NonnecessaryRootContingency (NonnecessaryRootsContingent)
open TruthCore.Logic (ExcludedMiddle)

/-- With excluded middle, every nonnecessary actual root makes some actual root
contingent: the derived relation between NONNECESSARY_VERSUS_CONTINGENT_ROOT_1
and _2 that the root-horn closures use inside their proofs
(`NecessaryRootFork.contingentRootOfNonnecessary`, which decides the accessible
absence and then each accessible world's existence). -/
theorem nonnecessaryRootsContingentOfExcludedMiddle {W B : Type} (m : Profile W B) (w : W)
    (hEM : ExcludedMiddle) : NonnecessaryRootsContingent m w :=
  TruthCore.Causality.NecessaryRootFork.contingentRootOfNonnecessary m w hEM

end TruthCore.Results.Causality.NonnecessaryRootContingency
