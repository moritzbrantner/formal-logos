module

public import TruthCore.Causality.GlobalGroundingScope

/-! #2296: the selected cone of a bearer of an occurring thought lies in the
thinker-local scope. Premise-free; it relates the two scope senses of
`WELL_FOUNDEDNESS_AND_ANTI_BRUTE_ROOT` (_3 `SelectedAncestry.Cone`, _1
`ThinkerGroundAncestor`) and asserts nothing about any real grounding relation. -/

@[expose] public section

namespace TruthCore.Results.Causality.ThinkerScopeCones

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.GlobalGroundingScope
  (BearerConesInThinkerScope thinkerGroundAncestor_of_cone)

/-- Every member of the selected cone of a bearer of an occurring thought is an
actual concrete ground-ancestor of a thinker: the cone member's ground path to
that bearer witnesses the thinker-local scope. -/
theorem bearerConesInThinkerScope {W B Episode : Type} (m : Profile W B)
    (Occurs : Episode → Prop) (Bears : B → Episode → Prop) (w : W) :
    BearerConesInThinkerScope m Occurs Bears w :=
  fun _ _ _ he hb => thinkerGroundAncestor_of_cone he hb

end TruthCore.Results.Causality.ThinkerScopeCones
