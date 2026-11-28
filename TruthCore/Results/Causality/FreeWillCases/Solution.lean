module

public import TruthCore.Causality.FreeWillCases
public import TruthCore.Results.Causality.WillVersusChance.Solution

/-! Free-will cases as tests of the will step: rollback, luck, reasons
explanation, Frankfurt and the consequence argument's rule β (analyst
formulations; attribution deferred). -/

@[expose] public section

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

theorem laws : Laws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. leeway is present luck
    rintro W B T R S P F A w y x ⟨p, v, _, hgb, hwv, hyv, hsame, hng⟩
    exact ⟨hgb.1, v, hwv, hyv, hsame, hng⟩
  · -- 2. rollback excludes contrastive reasons
    rintro W B T R S P E K F A M w y hFix hInv ⟨x, v, k, hwv, _, hyv, _, _, _, hapw, hnapv⟩
    exact hnapv ((hFix y w v k (hInv v hwv hyv)).1 hapw)
  · -- 3. responsiveness lives on varying set-ups
    intro W B T R S P E K F A M w y hFix
    refine ⟨?_, ?_⟩
    · rintro ⟨x, u, v, k, hwu, hwv, hyu, hyv, _, hau, hnav, _, _⟩
      exact ⟨u, v, hwu, hwv, hyu, hyv, fun hs => hnav ((hFix y u v k hs).1 hau)⟩
    · rintro hInv ⟨x, u, v, k, hwu, hwv, hyu, hyv, _, hau, hnav, _, _⟩
      have haw : M.ApprehendsAsGood w y k := (hFix y w u k (hInv u hwu hyu)).2 hau
      exact hnav ((hFix y w v k (hInv v hwv hyv)).1 haw)
  · -- 4. plural apprehension
    rintro W B T R S P E K F A M w y hFix ⟨_, p, x, v, k, _, hwv, _, hsame, hgb, hng, hgov, hreq⟩
    exact ⟨x, v, k, hwv, hgb.1, hng, hreq, hgov.1, (hFix y w v k hsame).1 hgov.1⟩
  · -- 5. the reasons flip
    rintro W B T R S P E K F A M w y ⟨hyw, p, x, v, k, hp, hwv, hyv, hsame, hgb, hng, hgov, hreq⟩
    exact ⟨⟨hyw, p, x, v, k, hp, hwv, hyv, hsame, hgb, hng, hgov, hreq⟩,
      ⟨hyw, p, x, v, hp, id, hwv, hyv, hsame, hgb, hng⟩⟩
  · -- 6. governance as rationality
    rintro W B T R S P E K F A M w y hGIR ⟨hyw, p, x, v, k, hp, hwv, hyv, hsame, hgb, hng, hgov, _⟩
    refine ⟨⟨hyw, p, x, v, hp, hGIR w y x k p hp hgov hgb, hwv, hyv, hsame, hgb, hng⟩, ?_⟩
    rintro hOne ⟨_, p', _, _, hp', hnr, _⟩
    exact hnr (hOne p p' hp hp' ▸ hGIR w y x k p hp hgov hgb)
  · -- 7. apprehension as intellect: the will-versus-chance chance core (law 13)
    rintro W B T R S P E K F A M HasIntellect HasWill w y hApp
      ⟨_, p, x, v, k, _, _, _, _, _, _, hgov, _⟩ hOne hWFI hWIRP
    have hI : HasIntellect y := hApp w y k hgov.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ :=
      TruthCore.Results.Causality.WillVersusChance.laws
    exact ⟨hI, fun hC => h13 W B T R S P F A HasIntellect HasWill w y hOne hC hI hWFI hWIRP⟩
  · -- 8. relocation
    intro W B T R S P E K F A w hK
    constructor
    · rintro ⟨M, hGIR, hGov⟩ y p x v hInv hyw hwv hyv hp hgb hng
      obtain ⟨k, hgov, _⟩ := hGov y p x v hInv hyw hwv hyv hp hgb hng
      exact hGIR y x k p hInv hp hgov hgb
    · intro hDNP
      obtain ⟨k0⟩ := hK
      refine ⟨{ Requirement := fun _ cl => ∃ x, cl = Clause.output x
                ApprehendsAsGood := fun _ _ _ => True
                SpecifiesGiving := fun w' y x _ =>
                  ∀ p, A.PowerOf y p → GivesBy F A w' y x p → A.Rational p
                Realized := fun _ _ _ _ => True }, ?_, ?_⟩
      · intro y x k p _ hp hgov hgb
        exact hgov.2.1 p hp hgb
      · intro y p x v hInv hyw hwv hyv _ _ hng
        exact ⟨k0, ⟨trivial, fun p' hp' hgb' => hDNP y p' x v hInv hyw hwv hyv hp' hgb' hng,
          fun _ _ => trivial⟩, ⟨x, rfl⟩⟩
  · -- 9. K for settledness
    intro W O out p q hp hpq o u hu
    exact hpq o u hu (hp o u hu)
  · -- 10. β under determinate options
    rintro W O out w ⟨_, hdet⟩ p q ⟨hp, hnp⟩ ⟨hpq, hnpq⟩
    refine ⟨hpq hp, ?_⟩
    rintro ⟨o, ⟨u0, hu0⟩, hall⟩
    have hnp0 : ¬ p u0 := fun hp0 =>
      hnpq ⟨o, ⟨u0, hu0⟩, fun u hu h => by
        have he := hdet o u u0 hu hu0
        subst he
        exact hall u hu (h hp0)⟩
    exact hnp ⟨o, ⟨u0, hu0⟩, fun u hu => (hdet o u u0 hu hu0) ▸ hnp0⟩
  · -- 11. luck under fixed governance
    intro W B T R S P E K F A M w y hFix hSucc
    refine ⟨?_, ?_⟩
    · rintro x ⟨hg, v, _, _, hsame, hng⟩
      refine ⟨hg, ?_⟩
      rintro ⟨p, k, _, _, hgov, hreq⟩
      exact hng (hSucc v y x k ((hFix y w v x k hsame).1 hgov) hreq)
    · rintro ⟨_, p, x, v, k, _, _, _, hsame, _, hng, hgov, hreq⟩
      exact hng (hSucc v y x k ((hFix y w v x k hsame).1 hgov) hreq)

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

theorem invariantSourceModels : InvariantSourceModels := by
  unfold InvariantSourceModels
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  fw_unfold <;> simp [Bool.forall_bool, Bool.exists_bool, Bg.forall_iff, Bg.exists_iff]

theorem humanContrast : HumanContrast := by
  unfold HumanContrast
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  fw_unfold <;> simp [Bool.forall_bool, Bool.exists_bool, Bg.forall_iff, Bg.exists_iff,
    V3.forall_iff, V3.exists_iff]

theorem frankfurtCases : FrankfurtCases := by
  unfold FrankfurtCases
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  fw_unfold <;> simp [Bool.forall_bool, Bool.exists_bool, Bg.forall_iff, Bg.exists_iff]

theorem Coin.forall_iff (p : Coin → Prop) : (∀ u, p u) ↔ p .untossed ∧ p .heads ∧ p .tails :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h1, h2, h3⟩ u => by cases u <;> assumption⟩

theorem Coin.exists_iff (p : Coin → Prop) : (∃ u, p u) ↔ p .untossed ∨ p .heads ∨ p .tails :=
  ⟨fun ⟨u, h⟩ => by cases u <;> simp_all, fun h => by
    rcases h with h | h | h <;> exact ⟨_, h⟩⟩

theorem coinCase : CoinCase := by
  unfold CoinCase
  have hN1 : NoChoiceAbout coinOutcome .untossed (fun u => u ≠ .tails) := by
    simp [NoChoiceAbout, coinOutcome, Bool.exists_bool, Coin.forall_iff, Coin.exists_iff]
  have hN2 : NoChoiceAbout coinOutcome .untossed (fun u => u ≠ .tails → u = .untossed) := by
    simp [NoChoiceAbout, coinOutcome, Bool.exists_bool, Coin.forall_iff, Coin.exists_iff]
  have hN3 : ¬ NoChoiceAbout coinOutcome .untossed (fun u => u = .untossed) := by
    simp [NoChoiceAbout, coinOutcome, Bool.exists_bool, Coin.forall_iff, Coin.exists_iff]
  refine ⟨hN1, hN2, hN3, fun hβ => hN3 (hβ _ _ hN1 hN2), ?_, laws.2.2.2.2.2.2.2.2.1 _ _ _⟩
  rintro ⟨_, hdet⟩
  exact absurd (hdet true .heads .tails (Or.inl rfl) (Or.inr rfl)) (by decide)

theorem oneActTermini : OneActTermini := by
  unfold OneActTermini
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [NoChoiceAbout]
  · rintro ⟨_, hdet⟩
    exact absurd (hdet () false true trivial trivial) (by decide)
  · exact ⟨fun b => ⟨b, rfl⟩, fun _ _ _ h h' => h.trans h'.symm⟩
  · simp [NoChoiceAbout]

theorem governedRouteModels : GovernedRouteModels := by
  unfold GovernedRouteModels
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  fw_unfold <;> simp [Bool.forall_bool, Bool.exists_bool, Bg.forall_iff, Bg.exists_iff,
    V3.forall_iff, V3.exists_iff]

/-- The certificate of laws and models. Premise-free. -/
theorem freeWillCasesControls : Controls :=
  ⟨laws, invariantSourceModels, humanContrast, frankfurtCases, coinCase, oneActTermini,
    governedRouteModels⟩

/-- The universal rationality bridge implies its restriction to beings with an
invariant set-up at `w` (backs the strength order). Constructive. -/
theorem governedGivingIsRationalWeakens {W B T R S P E K : Type}
    (F : TruthCore.Causality.Frame.CausalityFrame W B T R) (A : AgencyFrame W B S P)
    (M : Plan W B R E K) (w : W) (hGIR : GovernedGivingIsRational F A M) :
    InvariantGovernedGivingIsRational F A M w :=
  fun y x k p _ hp hgov hgb => hGIR w y x k p hp hgov hgb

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
  intro y p x v hInv hyw hwv hyv hp hgb hng
  obtain ⟨k, hgov, _⟩ := hGov y p x v hInv hyw hwv hyv hp hgb hng
  exact hGIR y x k p hInv hp hgov hgb

end TruthCore.Results.Causality.FreeWillCases
