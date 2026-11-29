module

public import TruthCore.Case.Catholicism.Root
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question105.Article5
public import TruthCore.Causality.SubtractionArgument

/-!
# The God of classical theism is what the Summa calls God (GOD_4 → GOD_2)

ST I q.105 a.5 (`CreatedAgentIsAppliedToActByGodReading`, statement 777646a5)
is read with the *Summa's* God, the free `God` parameter of the older stage-1
routes (GOD_2, DEF-GOD-AS-NAMED-IN-THE-SUMMA). Several stage-1/2 compositions
apply it to `Signature.IsGod` (GOD_4). That application needs the
identification stated here as its own OPEN premise: whatever is the God of
classical theism is what the Summa calls God. It is the converse of
`TruthCore.Causality.TermSenseForks.SummaGodIsClassicalGod` (e165f4aa).
Analyst formulation, unattributed; it is not provable without itself
(`classicalGodIsSummaGod_can_fail`).
-/

@[expose] public section

namespace TruthCore.Case.Catholicism

open TruthCore.Latin.Aquinas.SummaTheologiae

/-- GOD_4 → GOD_2 sense bridge: every bearer of the signature's `IsGod` (the
God of classical theism) falls under `God`, the Summa's God parameter of the
stage-1 routes. OPEN. -/
def ClassicalGodIsSummaGod (σ : Signature) (God : σ.Being → Prop) : Prop :=
  ∀ g, σ.IsGod g → God g

/-- ST I q.105 a.5 read at the Summa's God, together with the identification,
gives its reading at the God of classical theism. -/
theorem appliedToClassicalGod (σ : Signature) {Respect : Type}
    (MovedIn : σ.Being → Respect → Prop)
    (MovesIn : σ.Being → σ.Being → Respect → Prop)
    (CausesIn : σ.Being → σ.Being → Respect → Prop) (esse : Respect)
    (God : σ.Being → Prop)
    (hApplied : CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse God)
    (hIdentify : ClassicalGodIsSummaGod σ God) :
    CreatedAgentIsAppliedToActByGodReading MovedIn MovesIn CausesIn esse σ.IsGod :=
  fun g y hg => hApplied g y (hIdentify g hg)

/-- Omission control: the identification can fail. In the two-being signature
whose God of classical theism is `true`, a `God` parameter that holds of
nothing violates it, so it is not provable without itself. -/
theorem classicalGodIsSummaGod_can_fail :
    ¬ ClassicalGodIsSummaGod TruthCore.Causality.SubtractionArgument.Model.pairSignature
      (fun _ => False) :=
  fun h => h true rfl

end TruthCore.Case.Catholicism
