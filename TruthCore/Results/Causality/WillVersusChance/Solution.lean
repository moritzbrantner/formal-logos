module

public import TruthCore.Causality.WillVersusChance
public import TruthCore.Results.Modal.PrussPowerPremises.Solution

/-! Choice versus chance at a necessary, patientless source (stage two,
`66aecdd7`): the variation-ground principle excludes willed and chancy two-way
giving alike; one power, will and intellect make every giving willed; the Θ.5
principle restricted to non-rational powers turns an invariant two-way giver
into a being with will; composed with #1897's withholding holder. Analyst
reconstructions; attribution deferred. -/

@[expose] public section

namespace TruthCore.Results.Causality.WillVersusChance
open TruthCore.Causality.WillVersusChance
open TruthCore.Causality.WillVersusChance.Model
open TruthCore.Causality.Frame (CausalityFrame)
open TruthCore.Modal.PrussPowerPremises (GivesTo GivingSameIn TwoWayGiverAt
  ActualAbsenceByWithholding)
open TruthCore.Modal.PrussPowerPremises.Model (Bg theistG inertG necessitarianG gFrame allC uni
  gcEx gcAlways givesCHere givesCAlways noGiving gPower)
open TruthCore.Modal.ModalGrounding (SomeContingentConcreteAt NoActualContingentConcreteIn)
open TruthCore.Latin.Aquinas.SummaTheologiae (WillFollowsIntellectReading)

/-- Argument 1, VG excludes every invariant two-way giver. A two-way giver gives
`x` being at `w` and not at an accessible `v` where it exists, so its giving
differs between `w` and `v`; VG then makes the set-up differ, against its
invariance. Constructive. Nothing in the proof concerns the power exercised,
so willed and chancy two-way giving are excluded alike (controls, law 2). -/
theorem variationGroundExcludesTwoWayGiving {W B T R S P : Type}
    (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (w : W)
    (hVG : VariationNeedsVaryingSetup F A w) :
    NoTwoWayGiverWithInvariantSetup F A w := by
  intro y hInv ⟨hyw, x, v, hwv, hyv, hg, hng⟩
  exact hVG y v hwv hyw hyv (fun hs => hng ((hs x).1 hg)) (hInv v hwv hyv)

/-- Argument 2, the intellect route to willed giving. An intellectual `y` has
will (will follows intellect, `090be689`), hence a rational power `q`; each
giving of `y` exercises some power `p` of `y`; with one power, `p = q`, so the
giving exercises a rational power. Constructive. -/
theorem oneIntellectualPowerGivesWilledGiving {W B T R S P : Type}
    (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (HasIntellect HasWill : B → Prop)
    (hWill : WillFollowsIntellectReading HasIntellect HasWill)
    (hRat : WillIsRationalPower A HasWill)
    (hEx : GivingExercisesOwnPower F A) :
    OnePowerIntellectualGivingWilled F A HasIntellect := by
  intro y hI hOne v x hg
  obtain ⟨q, hq, hr⟩ := hRat y (hWill y hI)
  obtain ⟨p, hp, he⟩ := hEx v y x hg
  exact ⟨p, hp, hOne q p hq hp ▸ hr, he⟩

/-- Argument 3, the Θ.5 bridge decomposed. A two-way giver `y` with an invariant
set-up gives `x` being at `w` by some power `p`, and does not give it at an
accessible `v` where it exists with the same set-up; DNP′ makes `p` rational,
and a being with a rational power has will. Constructive. -/
theorem thetaFiveBridgeGivesWill {W B T R S P : Type}
    (F : CausalityFrame W B T R) (A : AgencyFrame W B S P) (HasWill : B → Prop) (w : W)
    (hD : SameSetupVariationIsRational F A w)
    (hEx : GivingExercisesOwnPower F A)
    (hRW : RationalPowerIsWill A HasWill) :
    InvariantSetupTwoWayGiversWill F A HasWill w := by
  intro y hInv ⟨hyw, x, v, hwv, hyv, hg, hng⟩
  obtain ⟨p, hp, he⟩ := hEx w y x hg
  exact hRW y p hp (hD y p x v hyw hwv hyv hp (hInv v hwv hyv) ⟨hg, he⟩ hng)

/-- Argument 4, #1897's withholding holder has will. Withholding with P5 makes
the holder a two-way giver at `w` (#1897 law 6); its set-up is invariant; the
conclusion of argument 3 gives it will. Constructive. -/
theorem withholdingHolderHasWill {W B T R S P : Type}
    (F : CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (PowerFor : W → B → (W → Prop) → Prop) (concrete : B → Prop) (HasWill : B → Prop) (w : W)
    (hWith : ActualAbsenceByWithholding F PowerFor concrete w)
    (hSome : SomeContingentConcreteAt F concrete w)
    (hInv : ActualAbsenceHoldersSetupInvariant F A PowerFor concrete w)
    (hWill : InvariantSetupTwoWayGiversWill F A HasWill w) :
    ActualAbsenceHolderHasWill F PowerFor concrete HasWill w := by
  obtain ⟨x, hxc, hx⟩ := hSome
  obtain ⟨y, hyw, hpow, v, hwv, _, hyv, hall⟩ := hWith
  have h2 : TwoWayGiverAt F w y := ⟨hyw, x, v, hwv, hyv, (hall x hxc hx).1, (hall x hxc hx).2⟩
  exact ⟨y, hyw, hpow, h2, hWill y (hInv y hpow) h2⟩

/-! ## Laws and models -/

theorem laws : Laws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W B T R S P F A w y hInv
    refine ⟨?_, ?_⟩
    · rintro ⟨_, v, hwv, hyv, _, z, _, hz⟩
      exact hz ((hInv v hwv hyv).2 z)
    · rintro ⟨_, v, hwv, hyv, _, hs⟩
      exact hs (hInv v hwv hyv)
  · intro W B T R S P F A w y hVG hInv
    refine ⟨?_, ?_⟩
    · rintro ⟨hyw, p, x, v, _, _, hwv, hyv, hsame, ⟨hg, _⟩, hng⟩
      exact hVG y v hwv hyw hyv (fun hs => hng ((hs x).1 hg)) hsame
    · rintro ⟨hyw, p, x, v, _, _, hwv, hyv, hsame, ⟨hg, _⟩, hng⟩
      exact hVG y v hwv hyw hyv (fun hs => hng ((hs x).1 hg)) hsame
  · intro W B T R S P F A w hVG y p x v hyw hwv hyv _ hsame hgb hng
    exact (hVG y v hwv hyw hyv (fun hs => hng ((hs x).1 hgb.1)) hsame).elim
  · intro W B T R S P F A w hD y ⟨hyw, p, x, v, hpow, hnr, hwv, hyv, hsame, hgb, hng⟩
    exact hnr (hD y p x v hyw hwv hyv hpow hsame hgb hng)
  · intro W B T R S P F A w y
    refine ⟨?_, ?_, fun _ _ _ => Iff.rfl⟩
    · rintro ⟨hyw, p, x, v, hpow, _, hwv, hyv, hsame, hgb, hng⟩
      exact ⟨hyw, p, x, v, hpow, fun h => h, hwv, hyv, hsame, hgb, hng⟩
    · rintro ⟨hyw, p, x, v, hpow, _, hwv, hyv, hsame, hgb, hng⟩
      exact ⟨hyw, p, x, v, hpow, trivial, hwv, hyv, hsame, hgb, hng⟩
  · intro W B T R S P F A HasWill w y hWR hW hOne ⟨_, p, _, _, hpow, hnr, _⟩
    obtain ⟨q, hq, hr⟩ := hWR y hW
    exact hnr (hOne q p hq hpow ▸ hr)
  · intro W B T R S P F A w y
    refine ⟨?_, ?_⟩
    · rintro ⟨hyw, p, x, v, _, _, hwv, hyv, _, ⟨hg, _⟩, hng⟩
      exact ⟨hyw, x, v, hwv, hyv, hg, hng⟩
    · rintro ⟨hyw, p, x, v, _, _, hwv, hyv, _, ⟨hg, _⟩, hng⟩
      exact ⟨hyw, x, v, hwv, hyv, hg, hng⟩

macro "wc_unfold" : tactic => `(tactic|
  simp only [WillFollowsIntellectReading, WillIsRationalPower, GivingExercisesOwnPower,
    OnePowerIntellectualGivingWilled, SameSetupVariationIsRational, RationalPowerIsWill,
    InvariantSetupTwoWayGiversWill, ActualAbsenceHoldersSetupInvariant,
    ActualAbsenceHolderHasWill, SetupInvariantAt, OnePower, WilledTwoWayAt,
    PropensityChanceAt, VariationNeedsVaryingSetup, NoTwoWayGiverWithInvariantSetup,
    SetupVariationAt, IncidentalVariationAt, SetupSameIn, GivesBy,
    ActualAbsenceByWithholding, SomeContingentConcreteAt, NoActualContingentConcreteIn,
    TwoWayGiverAt, GivingSameIn, GivesTo, TruthCore.German.Kant.CosmologicalInference.ContingentAt,
    AgencyFrame.reclassify, simpleRational, simpleChancy, twoPowerChancer, idleRational,
    powerless, varyingState, concurrence, onlyG, nobody,
    theistG, inertG, necessitarianG, gFrame, allC, uni, gcEx, gcAlways, givesCHere,
    givesCAlways, noGiving, gPower])

theorem theistNonvacuity : TheistNonvacuity := by
  unfold TheistNonvacuity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  wc_unfold <;> simp [Bool.forall_bool, Bool.exists_bool]

theorem chanceRival : ChanceRival := by
  unfold ChanceRival
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  wc_unfold <;> simp [Bool.forall_bool, Bool.exists_bool,
    TruthCore.Modal.PrussPowerPremises.Model.Bg.forall_iff]

theorem intellectualChancer : IntellectualChancer := by
  unfold IntellectualChancer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  wc_unfold <;> simp [Bool.forall_bool, Bool.exists_bool,
    TruthCore.Modal.PrussPowerPremises.Model.Bg.forall_iff]

theorem omissions : Omissions := by
  unfold Omissions
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  wc_unfold <;> simp [Bool.forall_bool, Bool.exists_bool,
    TruthCore.Modal.PrussPowerPremises.Model.Bg.forall_iff]

theorem senseModels : SenseModels := by
  unfold SenseModels
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
  wc_unfold <;> simp [Bool.forall_bool, Bool.exists_bool,
    TruthCore.Modal.PrussPowerPremises.Model.Bg.forall_iff,
    TruthCore.Modal.PrussPowerPremises.Model.Bg.exists_iff]

/-- Argument 5, the certificate of laws and models. Premise-free. -/
theorem willVersusChanceControls : Controls :=
  ⟨laws, theistNonvacuity, chanceRival, intellectualChancer, omissions, senseModels⟩

end TruthCore.Results.Causality.WillVersusChance
