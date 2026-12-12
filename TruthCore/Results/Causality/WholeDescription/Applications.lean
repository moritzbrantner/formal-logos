module

public import TruthCore.Results.Causality.WholeDescription.Solution
public import TruthCore.Causality.SpineRivalsAttributes

/-! Further readings of the same interpretation. Attribution deferred. -/
@[expose] public section
namespace TruthCore.Results.Causality.WholeDescription
open TruthCore.Causality.WholeDescription.Control
open TruthCore.Causality.WorldwiseCompositeGround (Body)
open TruthCore.Causality.WorldwiseCompositeGround.Body
open TruthCore.Causality.SpineRivalsAttributes (UncausedCompositeReading)
open TruthCore.Results.Causality.SharedOrigins (localBody)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism

/-- The broader classification can include additional kinds of composition.
The original assignment to the component parameter is retained here. -/
theorem incompatible (w : World) (Composite : Body → Prop)
    (extendsParts : ∀ x, composite w x → Composite x) :
    let G := frame w
    UncausedCompositeReading Composite G.CausesIn G.esse ∧
    ∀ name : Body → Prop, GodNamesTheFullyDescribedPrinciple G.InAct G.MoreIn
      G.CausesIn G.esse (component w) name → ¬ GodIsSimple name Composite := by
  intro G
  obtain ⟨_, _, _, _, names, comp, _⟩ := tests.2.2.2 w
  have hc := extendsParts whole comp
  exact ⟨⟨whole, hc, fun c h =>
    WorldwiseCompositeGround.noIncomingWhole false (localBody w c) h.1⟩,
    fun name h simple => simple whole ((names name).mp h) hc⟩

open PrimaPars.Question3.Article7Uniting

/-- On this table, even self-causation of esse is absent. Dropping the
efficiency or distinctness requirements alone cannot save both claims. -/
theorem noJointUniter (w : World) (Unites : Body → Body → Body → Body → Prop)
    (pairs : DiverseUnitedOnlyThroughUnitingCauseReading (component w) Unites) :
    ¬ UnitingCauseCausesBeingReading Unites (frame w).CausesIn (frame w).esse := by
  obtain ⟨_, _, _, _, _, comp, two, _⟩ := tests.2.2.2 w
  obtain ⟨a, b, ha, hb, ne⟩ := two whole comp
  obtain ⟨c, unites⟩ := pairs whole a b ha hb ne
  exact fun h => WorldwiseCompositeGround.noIncomingWhole false (localBody w c)
    (h c a b whole unites).1

end TruthCore.Results.Causality.WholeDescription
