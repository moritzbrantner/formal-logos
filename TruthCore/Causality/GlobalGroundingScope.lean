module

public import TruthCore.Causality.SelectedRelationWF
public import TruthCore.Results.Causality.CogitoNecessaryConcrete.Solution
public import TruthCore.Results.Causality.SelectedAncestry.Solution

/-!
# The global well-foundedness and anti-brute-root premises (#2284)

Source-free and stipulative: an analyst's name for the pair of premises that
`necessaryConcreteOfGroundedContingents` takes and that the thinker-local and
selected-cone premises restrict.

`DISAMB-THINKER-LOCAL-VS-GLOBAL-GROUNDING` contrasts scopes of one pair of
premises, a well-foundedness premise and an anti-brute-root premise:

* thinker-local: `ThinkerGroundingAccessible` and `ThinkerAncestryGrounded`,
  over the actual concrete ground-ancestry of a bearer of an occurring thought
  (sense _1, `GroundAncestor`);
* selected-cone: `ConeWellFounded` and `ConeContingentGrounded`, over the
  complete actual ancestry cone of one selected existent (sense _3, `Cone`);
* global: well-foundedness of the selected relation over the whole candidate
  carrier (`WholeCarrierGroundingWF`) and an actual concrete ground for every
  actual contingent concretum (`EveryContingentGroundedAt`):
  `GlobalGroundingPremises` here, sense _4.

Sense _2 named `NecessaryRootFork.ActualRoot`, a root predicate and not a scope
of these premises, and is retired as misregistered.

* `thinkerLocal_of_global`: the global pair implies the thinker-local pair
  (`globalImpliesLocal`).
* `coneLocal_of_global`: the global pair implies the selected-cone pair
  (`actualGroundingWF_of_wholeCarrier` and `scopeComparison`).
* `global_strictly_stronger`: not conversely. In `strictProfile` at `true`
  both thinker-local premises hold for the thinker's thought while the global
  pair fails (`strictlyWeaker`).

Neither pair is asserted of any real relation.
-/

@[expose] public section

namespace TruthCore.Causality.GlobalGroundingScope

open TruthCore.Causality.BruteFoundationBoundary
open TruthCore.Causality.CogitoNecessaryConcrete
open TruthCore.Causality.SelectedAncestry (ConeWellFounded ConeContingentGrounded)
open TruthCore.Causality.SelectedRelationWF

variable {W B Episode : Type}

/-- The global premises: the selected relation `grounds w` is well-founded over
the whole candidate carrier, and every concretum that exists and is contingent
at `w` has an actual concrete ground at `w`. Neither conjunct is restricted to
the ancestry of a thinker or of a selected existent. -/
def GlobalGroundingPremises (m : Profile W B) (w : W) : Prop :=
  WholeCarrierGroundingWF m w ∧ EveryContingentGroundedAt m w

/-- The global premises imply the thinker-local premises, for every thought
interpretation. -/
theorem thinkerLocal_of_global (m : Profile W B) (Occurs : Episode → Prop)
    (Bears : B → Episode → Prop) (w : W) (h : GlobalGroundingPremises m w) :
    ThinkerGroundingAccessible m Occurs Bears w ∧
      ThinkerAncestryGrounded m Occurs Bears w :=
  ⟨(TruthCore.Results.Causality.CogitoNecessaryConcrete.globalImpliesLocal
      W B Episode m Occurs Bears w).1 h.1,
    (TruthCore.Results.Causality.CogitoNecessaryConcrete.globalImpliesLocal
      W B Episode m Occurs Bears w).2 h.2⟩

/-- The global premises imply the selected-cone premises, for every selected
existent. -/
theorem coneLocal_of_global (m : Profile W B) (w : W) (selected : B)
    (h : GlobalGroundingPremises m w) :
    ConeWellFounded m w selected ∧ ConeContingentGrounded m w selected :=
  ⟨(TruthCore.Results.Causality.SelectedAncestry.scopeComparison W B m w selected).1
      (actualGroundingWF_of_wholeCarrier m w h.1),
    (TruthCore.Results.Causality.SelectedAncestry.scopeComparison W B m w selected).2 h.2⟩

/-- The thinker-local premises do not imply the global ones: in `strictProfile`
at `true`, with one occurring thought borne by the thinker, both thinker-local
premises hold and the global pair fails (the `left`/`right` grounding cycle
breaks well-foundedness, and `brute` is an actual contingent concretum with no
actual concrete ground). -/
theorem global_strictly_stronger :
    ThinkerGroundingAccessible strictProfile (fun _ : Unit => True) strictBears true ∧
      ThinkerAncestryGrounded strictProfile (fun _ : Unit => True) strictBears true ∧
      ¬ GlobalGroundingPremises strictProfile true := by
  obtain ⟨_, _, _, _, hAcc, hGrounded, _, _, _, hNotWF, _⟩ :=
    TruthCore.Results.Causality.CogitoNecessaryConcrete.strictlyWeaker
  exact ⟨hAcc, hGrounded, fun h => hNotWF h.1⟩

end TruthCore.Causality.GlobalGroundingScope
