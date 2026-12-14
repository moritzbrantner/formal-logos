module

public import TruthCore.Ontology.ConcreteAbstract
public import TruthCore.Logic.CogitoConcrete
public import TruthCore.Causality.SpineRivalsRootEsse

/-!
# The floor statements about concreteness, read in the adopted sense

`InhabitedConcreteAt m concrete w` and its rival `OnlyNonConcreteExistAt m
concrete w` take `concrete` as a free predicate. Their statement records read
it in the adopted sense of concreteness, having esse in re
(`HasEsseInRe InAct esse`, `DEF-CONCRETE-ESSE-IN-RE`). The two lemmas here
fill the parameter with that predicate and say what each statement then
asserts. They add no premise and settle nothing about either statement.
-/

@[expose] public section

namespace TruthCore.Ontology.ConcreteEsseInstances

open TruthCore.German.Kant.CosmologicalInference (Ontic)
open TruthCore.Ontology.ConcreteAbstract (HasEsseInRe)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Causality.SpineRivalsRootEsse (OnlyNonConcreteExistAt)

variable {W B R : Type}

/-- In the adopted sense, "something concrete exists at `w`" says that some
candidate is in act with respect to esse and exists at `w`. -/
theorem inhabitedConcreteAt_esse_iff (m : Ontic W B) (InAct : B → R → Prop)
    (esse : R) (w : W) :
    InhabitedConcreteAt m (HasEsseInRe InAct esse) w ↔
      ∃ b, InAct b esse ∧ m.ExistsAt w b := Iff.rfl

/-- In the adopted sense, the rival says that something exists at `w` and
nothing that exists at `w` is in act with respect to esse. -/
theorem onlyNonConcreteExistAt_esse_iff (m : Ontic W B) (InAct : B → R → Prop)
    (esse : R) (w : W) :
    OnlyNonConcreteExistAt m (HasEsseInRe InAct esse) w ↔
      (∃ b, m.ExistsAt w b) ∧ ∀ b, m.ExistsAt w b → ¬ InAct b esse := Iff.rfl

/-- The two statements exclude each other for every reading of `concrete`. -/
theorem inhabited_excludes_onlyNonConcrete (m : Ontic W B) (concrete : B → Prop)
    (w : W) :
    InhabitedConcreteAt m concrete w → ¬ OnlyNonConcreteExistAt m concrete w :=
  fun ⟨b, hc, he⟩ h => h.2 b he hc

end TruthCore.Ontology.ConcreteEsseInstances
