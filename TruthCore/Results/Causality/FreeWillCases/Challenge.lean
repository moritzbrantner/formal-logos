import TruthCore.Causality.FreeWillCases
import TruthCore.Results.Causality.WillVersusChance.Solution

/-! Free-will cases as tests of the will step: rollback, luck, reasons
explanation, Frankfurt and the consequence argument's rule β (analyst
formulations; attribution deferred). -/

set_option linter.unusedSimpArgs false

namespace TruthCore.Results.Causality.FreeWillCases
open TruthCore.Causality.FreeWillCases
open TruthCore.Causality.FreeWillCases.Model
open TruthCore.Causality.WillVersusChance (AgencyFrame SetupSameIn SetupInvariantAt GivesBy OnePower
  PropensityChanceAt WilledTwoWayAt InvariantSetupVariationIsRational WillIsRationalPower
  SetupVariationAt AgencyFrame.reclassify)
open TruthCore.Causality.WillVersusChance.Model (simpleRational simpleChancy threeWorldG
  threeWorldChancy zFlag)
open TruthCore.Causality.PracticalSpecification (Plan Governing Meets Clause)
open TruthCore.Modal.PrussPowerPremises (GivesTo GivingSameIn)
open TruthCore.Modal.PrussPowerPremises.Model (Bg V3 Bg.forall_iff Bg.exists_iff V3.forall_iff
  V3.exists_iff theistG gFrame uni gcEx gcAlways givesCHere givesCAlways)
open TruthCore.Latin.Aquinas.SummaTheologiae (WillFollowsIntellectReading)

macro "fw_unfold" : tactic => `(tactic|
  simp only [ApprehensionFixedBySetup, GovernedGivingIsRational, ContrastiveReasonsAt,
    GovernanceFixedBySetup, GovernedOutputIsGiven, InvariantWithheldGivingGoverned,
    InvariantGovernedGivingIsRational, gratuitousPlan,
    InvariantSetupVariationIsRational,
    GovernedTwoWayAt, ReasonsResponsiveAt, GuidanceControlAt, LeewayControlAt, PresentLuckAt,
    UnguidedOutcomeAt, Governing, Meets, SetupSameIn, SetupInvariantAt, GivesBy,
    PropensityChanceAt, WilledTwoWayAt, SetupVariationAt, GivingSameIn, GivesTo,
    TruthCore.Causality.ThroughWill.RationallyGivesAt, AgencyFrame.reclassify,
    twoStandards, noPlan, driftingPlan, humanAgency, humanPlan, antiTrackingPlan,
    frankfurtFrame, frankfurtAgency, frankfurtPlan,
    TruthCore.Causality.ThroughWill.Control.model, TruthCore.Causality.ThroughWill.Control.agency,
    simpleRational, simpleChancy, threeWorldG, threeWorldChancy, zFlag,
    theistG, gFrame, uni, gcEx, gcAlways, givesCHere, givesCAlways])

/-- The certificate of laws and models. Premise-free. -/
theorem freeWillCasesControls : Controls := by
  sorry

/-- The universal rationality bridge implies its restriction to beings with an
invariant set-up at `w` (backs the strength order). Constructive. -/
theorem governedGivingIsRationalWeakens {W B T R S P E K : Type}
    (F : TruthCore.Causality.Frame.CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (M : Plan W B R E K) (w : W) (hGIR : GovernedGivingIsRational F A M) :
    InvariantGovernedGivingIsRational F A M w := by
  sorry

/-- The governed route to DNP_inv (`55892476`). If, at `w`, an owned power
exercised in a governed giving by a being with an invariant set-up is rational,
and every withheld giving at a being with an
invariant set-up is governed by an apprehended standard requiring it, then
DNP_inv holds. A two-step composition through the substantive middle term
`Governing`. Its discriminating premise is the governance premise, the
libertarian thesis applied to the source. Constructive. -/
theorem governedRouteGivesInvariantRationality {W B T R S P E K : Type}
    (F : TruthCore.Causality.Frame.CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (M : Plan W B R E K) (w : W)
    (hGIR : InvariantGovernedGivingIsRational F A M w)
    (hGov : InvariantWithheldGivingGoverned F A M w) :
    InvariantSetupVariationIsRational F A w := by
  sorry

end TruthCore.Results.Causality.FreeWillCases
