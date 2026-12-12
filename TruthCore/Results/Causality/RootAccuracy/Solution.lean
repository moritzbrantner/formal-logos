module

public import TruthCore.Causality.RootAccuracy

@[expose] public section

namespace TruthCore.Results.Causality.RootAccuracy
open TruthCore.Logic.ParetoDominance
open TruthCore.Logic.EpistemicReasonDefinitionFork
open TruthCore.Logic.FoundationPreference
open TruthCore.Explanation.InquiryPresence
open TruthCore.Case.Catholicism
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.RootAccuracy

private theorem improves (p : Prop) :
    StrictlyDominates (accuracy p (some true)) (accuracy p none) ↔ p := by
  constructor
  · exact fun h => h.1 false rfl
  · exact fun h => ⟨fun _ _ => h, fun le => Bool.noConfusion (le true h)⟩

private theorem beatsDenial (p : Prop) (h : ¬¬ p) :
    StrictlyDominates (accuracy p (some true)) (accuracy p (some false)) :=
  ⟨fun _ no => (h no).elim, fun le => h fun yes => (le true yes) yes⟩

-- To refute permission to suspend, a putative permission would
-- contradict any positive witness. No witness is extracted from ¬¬p.
private theorem onlyYes (p : Prop) : sole p ↔ ¬¬ p := by
  constructor
  · intro only no
    have canDeny : Permitted (Set.univ : Set Unit) (fun _ => p) (some false) := by
      rintro ⟨b, _, h⟩
      exact (h () trivial).2 (fun _ _ => no)
    cases (only (some false)).mp canDeny
  · intro nn x
    constructor
    · intro permitted
      cases x with
      | none =>
        exact (nn fun yes =>
          permitted ⟨some true, trivial, fun _ _ => (improves p).mpr yes⟩).elim
      | some b =>
        cases b with
        | false => exact (permitted ⟨some true, trivial, fun _ _ => beatsDenial p nn⟩).elim
        | true => rfl
    · rintro rfl ⟨b, _, h⟩
      exact nn fun yes => (h () trivial).2 (fun _ _ => yes)

theorem againstDenial {B : Type} (name : B → Prop) (h : NoDenial name) :
    AgainstDenial name := by
  exact ⟨⟨fun _ no => (h no).elim, fun le => h (le false rfl)⟩,
    beatsDenial _ h, (onlyYes _).mpr h⟩

theorem affirmative {B : Type} (name : B → Prop) (h : GodExists name) :
    OverSuspension name := by
  exact ⟨(improves _).mpr h, fun _ => rfl, fun _ => h⟩

theorem boundary : Boundary := by
  refine ⟨fun p => ⟨onlyYes p, improves p, fun win => win.2 (fun _ => rfl)⟩, ?_⟩
  constructor
  · intro upgrade P
    obtain ⟨_, _, _, _, nn, _, _, iffCases⟩ := RootJudgment.casesAtTwo P
    exact iffCases.mp ((improves _).mp (upgrade P ((onlyYes _).mpr nn)).1)
  · intro em P _
    obtain ⟨_, _, _, _, _, _, _, iffCases⟩ := RootJudgment.casesAtTwo P
    exact affirmative _ (iffCases.mpr (em P))

theorem comparative {B : Type} (name : B → Prop) (f : Frame)
    (gain : AgainstDenial name) (standard : Licensed f) :
    BeliefComparison name f := by
  intro I R _ a content against rank yes no survey
  have h := standard _ _ _ _ a content against _ _ rank survey
  have reason := h.2.1 true trivial false trivial gain.2.1
  have nn := (onlyYes _).mp gain.2.2
  exact ⟨h.1 false trivial true trivial gain.2.1, reason.1, reason.2,
    fun refuse => nn fun p => refuse (yes.mpr p), fun hno => nn (no.mp hno)⟩

end TruthCore.Results.Causality.RootAccuracy
