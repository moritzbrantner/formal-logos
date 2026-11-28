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

end TruthCore.Results.Causality.FreeWillCases
