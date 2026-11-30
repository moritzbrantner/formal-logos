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
  (sense _1, `ThinkerGroundAncestor`, #2292);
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
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt ContingentAt)

variable {W B Episode : Type}

/-! `ThinkerGroundAncestor`, the thinker-local scope (sense _1, #2292), is
declared in this namespace by `TruthCore.Causality.CogitoNecessaryConcrete`,
earlier in that file than the thinker-local vocabulary stated over it, which
this module imports (#2296). -/

/-- `ThinkerAncestryGrounded` is the anti-brute-root premise restricted to the
thinker-local scope `ThinkerGroundAncestor`, and to nothing wider or narrower.
Since #2296 its body is stated over that scope, so this holds by `Iff.rfl`. -/
theorem thinkerAncestryGrounded_iff (m : Profile W B) (Occurs : Episode → Prop)
    (Bears : B → Episode → Prop) (w : W) :
    ThinkerAncestryGrounded m Occurs Bears w ↔
      ∀ x, ThinkerGroundAncestor m Occurs Bears w x → m.concrete x →
        m.ontic.ExistsAt w x → ContingentAt m.ontic w x →
          ∃ y, ActualConcreteGround m w y x :=
  Iff.rfl

/-- The thinker-local necessary-ancestor conclusion places its witness in the
thinker-local scope (by `Iff.rfl` since #2296). -/
theorem necessaryConcreteAncestorOfThinker_iff (m : Profile W B)
    (Occurs : Episode → Prop) (Bears : B → Episode → Prop) (w : W) :
    NecessaryConcreteAncestorOfThinker m Occurs Bears w ↔
      ∃ x, ThinkerGroundAncestor m Occurs Bears w x ∧ m.concrete x ∧
        m.ontic.ExistsAt w x ∧ NecessaryAt m.ontic w x :=
  Iff.rfl

/-- How the thinker-local and selected-cone scopes relate: an actual concrete
candidate lies in the thinker-local scope exactly when it lies in the selected
cone of some bearer of an occurring thought. The thinker-local scope is the
union of the bearers' cones; neither scope sense is the other. -/
theorem thinkerGroundAncestor_iff_cone (m : Profile W B) (Occurs : Episode → Prop)
    (Bears : B → Episode → Prop) (w : W) (x : B)
    (hx : NecessaryRootFork.ActualConcrete m w x) :
    ThinkerGroundAncestor m Occurs Bears w x ↔
      ∃ b e, Occurs e ∧ Bears b e ∧ SelectedAncestry.Cone m w b x := by
  constructor
  · rintro ⟨b, e, he, hb, ha⟩
    exact ⟨b, e, he, hb, hx, ha⟩
  · rintro ⟨b, e, he, hb, _, ha⟩
    exact ⟨b, e, he, hb, ha⟩

/-- The one-way inclusion of the selected-cone scope in the thinker-local scope
(#2296): every member of the selected cone of a bearer `b` of an occurring
thought `e` is an actual concrete ground-ancestor of a thinker. No
`ActualConcrete` side condition is needed in this direction. -/
theorem thinkerGroundAncestor_of_cone {m : Profile W B} {Occurs : Episode → Prop}
    {Bears : B → Episode → Prop} {w : W} {b : B} {e : Episode} {x : B}
    (he : Occurs e) (hb : Bears b e) :
    SelectedAncestry.Cone m w b x → ThinkerGroundAncestor m Occurs Bears w x :=
  fun hx => ⟨b, e, he, hb, hx.2⟩

/-- The selected cone (sense _3) of every bearer of an occurring thought lies
in the thinker-local scope (sense _1) at `w`. This is the relation by which
the thinker-local and cone-scoped Cogito arguments pass between the two scopes:
restricting a thinker-scoped universal to a bearer's cone (`6903f415`) and
placing a witness from a bearer's cone in the thinker scope (`a66aacdc`). The
converse needs actual concreteness (`thinkerGroundAncestor_iff_cone`). -/
def BearerConesInThinkerScope (m : Profile W B) (Occurs : Episode → Prop)
    (Bears : B → Episode → Prop) (w : W) : Prop :=
  ∀ b e x, Occurs e → Bears b e → SelectedAncestry.Cone m w b x →
    ThinkerGroundAncestor m Occurs Bears w x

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
