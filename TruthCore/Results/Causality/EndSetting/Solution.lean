module

public import TruthCore.Causality.EndSetting
public import TruthCore.Results.Causality.GiverAccess.Solution

@[expose] public section
namespace TruthCore.Results.Causality.EndSetting
open TruthCore.Causality.EndSetting
open TruthCore.Causality.GiverAccess (Access givers)
open TruthCore.Causality.GiverAccess.Control
open TruthCore.Causality.EsseCauseEfficiency (EfficiencyProfile)
open TruthCore.Causality.EndSetting.Control
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

theorem accessFromDirection {B P R D C : Type}
    (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (Has : B → D → Prop) (wisdom : D)
    (InPotency : B → R → Prop) (trial : B → Set B → Prop)
    (choose : B → B → Set B → Prop) (only : B → Set B → C)
    (App Ground : B → C → Prop)
    (hDir : Direction q Participated Total trial choose)
    (hDiff : Conflicts q Participated Total trial)
    (hRead : Uptake q Participated Total Has wisdom InPotency trial choose only App Ground) :
    Access q Participated Total Has wisdom InPotency only App Ground := by
  intro g x act wise hx hp hg
  obtain ⟨d, read⟩ := hRead g x act wise hx hp hg
  obtain ⟨S, T, hs, ht, ident⟩ := hDiff x hx hp g hg
  have covers (U : Set B) (hu : trial x U) :
      givers q Total x ⊆ matchesEnd U (choose x d U) :=
    fun b hb => hDir x hx hp b hb d U hu
  have onlyG (b : B) (bs : b ∈ S ↔ choose x d S)
      (bt : b ∈ T ↔ choose x d T) : b = g :=
    ident b (bs.trans (hDir x hx hp g hg d S hs).symm)
      (bt.trans (hDir x hx hp g hg d T ht).symm)
  refine ⟨matchesEnd S (choose x d S), matchesEnd T (choose x d T), ?_,
    read S hs (covers S hs), read T ht (covers T ht)⟩
  intro b hb c hc
  exact (onlyG b hb.1 hb.2).trans (onlyG c hc.1 hc.2).symm

open TruthCore.Case.Catholicism (TransferRole)

/-- A complete record identifies the source as setter exactly when
no other candidate issues the same instructions on every admitted test. -/
theorem recordCriterion (A : Range) (run : Role → Prop → Prop) :
    AdmitsCriterion (record A run) (· = .source) ↔
      ∀ b : Role, (∀ S : Set Role, A S → (b ∈ S ↔ TransferRole.source ∈ S)) →
        b = .source := by
  constructor
  · intro h b same
    have eq : record A run b = record A run .source := by
      funext d S
      change (b ∈ S.val, run d (b ∈ S.val)) =
        (TransferRole.source ∈ S.val, run d (TransferRole.source ∈ S.val))
      rw [propext (same S.val S.property)]
    exact ((Logic.CorrectionCriterion.characterization.1 _ _ _ _).mp h _ _ eq).mpr rfl
  · intro ident
    refine ⟨fun log => ∀ S : {S : Set Role // A S},
      (log .producer S).1 ↔ TransferRole.source ∈ S.val, ?_⟩
    intro b
    exact ⟨fun h => ident b (fun S hs => h ⟨S, hs⟩), fun e => e.symm ▸ fun _ => Iff.rfl⟩

private theorem bothSource (b : Role) (l : left b) (r : right b) : b = .source := by
  rcases l with h | h
  · exact h
  · exact r.resolve_right (by rw [h]; decide)

private theorem distinct : conflicts two := by
  intro x _ _ g hg
  have e : g = .source := hg.2.1
  subst g
  exact ⟨left, right, Or.inl rfl, Or.inr rfl,
    fun b l r => bothSource b (l.mpr (Or.inl rfl)) (r.mpr (Or.inl rfl))⟩

private theorem direction (A : Range) : directs .source A := by
  intro x _ _ g hg d S _
  have e : g = .source := hg.2.1
  subst g
  exact Iff.rfl

private theorem readMatches (s : Role) (A H : Range)
    (admit : ∀ S : Set Role, A S → (TransferRole.source ∈ S ↔ s ∈ S) →
      H (matchesEnd S (s ∈ S))) : uptake s A H := by
  intro g x _ _ _ hp hg
  change x = .producer at hp
  subst x
  have e : g = .source := hg.2.1
  subst g
  refine ⟨.recipient, ?_⟩
  intro S hs ok
  have hx := ok hg
  have ha : app H .source (claim .producer (matchesEnd S (s ∈ S))) :=
    ⟨rfl, admit S hs hx⟩
  exact ⟨ha, ha, hx⟩

private theorem closedUnderMatch {S : Set Role} {E : Type} {obs : Role → E}
    (h : AdmitsCriterion obs S) (p : Prop) : AdmitsCriterion obs (matchesEnd S p) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun e => f e ↔ p, fun b => iff_congr (hf b) Iff.rfl⟩

private theorem outcome {s : Role} {A H : Range} (h : directs s A)
    (hc : conflicts A) (hu : uptake s A H) : access H :=
  accessFromDirection q participates total (has H) () potency (fun _ => A)
    (policy s) claim (app H) (basis H) h hc hu

theorem tests : Control.Tests := by
  obtain ⟨_, ⟨c, cj, ca, ck⟩, ⟨_, _, sj, sk⟩, _, _, jj, jk⟩ := GiverAccess.tests
  have l : coarse left := ⟨id, fun _ => Iff.rfl⟩
  have uc : uptake .source coarse coarse :=
    readMatches _ _ _ (fun _ h _ => closedUnderMatch h _)
  have ud : uptake .supporter two coarse := by
    apply readMatches
    intro S h same
    rcases h with rfl | rfl
    · exact closedUnderMatch l _
    · have impossible : right .supporter := same.mp (Or.inl rfl)
      cases impossible with
      | inl h => cases h
      | inr h => cases h
  have us : uptake .source two separate := by
    apply readMatches
    intro S h _
    rcases h with rfl | rfl
    · exact .inl (closedUnderMatch l _)
    · exact .inr (closedUnderMatch (obs := right) (S := right) ⟨id, fun _ => Iff.rfl⟩ _)
  have uj : uptake .source two joint := by
    apply readMatches
    intro S h _
    apply closedUnderMatch (obs := both)
    rcases h with rfl | rfl
    · exact ⟨Prod.fst, fun _ => Iff.rfl⟩
    · exact ⟨Prod.snd, fun _ => Iff.rfl⟩
  refine ⟨⟨direction _, uc, fun h => ca (outcome (direction _) h uc), c, cj, ca, ck⟩,
    ⟨distinct, ud, fun h => ca (outcome h distinct ud), direction _,
      fun h => ca (outcome (direction _) distinct h)⟩,
    ⟨us, outcome (direction _) distinct us, sj, sk⟩,
    ⟨uj, outcome (direction _) distinct uj, jj, jk⟩, ?_, ?_⟩
  · intro run
    have same : record coarse run .source = record coarse run .supporter := by
      funext d S
      have eq : left .source = left .supporter :=
        propext (iff_of_true (Or.inl rfl) (Or.inr rfl))
      have e : TransferRole.source ∈ S.val ↔ TransferRole.supporter ∈ S.val :=
        (Logic.CorrectionCriterion.characterization.1 _ _ _ _).mp S.property _ _ eq
      change (TransferRole.source ∈ S.val, run d (TransferRole.source ∈ S.val)) =
        (TransferRole.supporter ∈ S.val, run d (TransferRole.supporter ∈ S.val))
      rw [propext e]
    refine ⟨same, ?_, (recordCriterion two run).mpr ?_⟩
    · intro h
      have bad : TransferRole.supporter = .source :=
        ((Logic.CorrectionCriterion.characterization.1 _ _ _ _).mp h _ _ same).mp rfl
      cases bad
    · exact fun b h => bothSource b ((h left (.inl rfl)).mpr (Or.inl rfl))
        ((h right (.inr rfl)).mpr (Or.inl rfl))
  · constructor
    · intro h
      have same : descriptions .source = descriptions .supporter := rfl
      have bad : TransferRole.supporter = .source :=
        ((Logic.CorrectionCriterion.characterization.1 _ _ _ _).mp h _ _ same).mp rfl
      cases bad
    · exact ⟨fun e => e.2.1 ∧ e.2.2, fun b =>
        ⟨fun h => bothSource b h.1 h.2, fun e => by subst b; exact ⟨Or.inl rfl, Or.inl rfl⟩⟩⟩

open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.SelfQuestion (Recipient)
open TruthCore.Causality.ParticipatedEsseScale (GivingPreservesDeterminations)
open TruthCore.Causality.RootPerfectionIntellect (WisdomIsPure PureActRootsKnowThemselves)
open TruthCore.Causality.GiverAccess (Integration Reference)

theorem rootsByDirection {W B P R D C : Type}
    (m : Profile W B) (w : W) (q : EfficiencyProfile B P R)
    (Participated : B → Prop) (Total : B → B → R → Prop)
    (Pure : D → Prop) (Has : B → D → Prop) (wisdom : D) (InPotency : B → R → Prop)
    (trial : B → Set B → Prop) (choose : B → B → Set B → Prop)
    (only : B → Set B → C) (About Correct : C → B → Prop) (App Ground : B → C → Prop)
    (hRecipient : Recipient m w q Participated Total Has wisdom)
    (hPreserve : GivingPreservesDeterminations q Participated Total Pure Has)
    (hPure : WisdomIsPure Pure wisdom)
    (hDir : Direction q Participated Total trial choose)
    (hDiff : Conflicts q Participated Total trial)
    (hRead : Uptake q Participated Total Has wisdom InPotency trial choose only App Ground)
    (hJoin : Integration only App Ground)
    (hReference : Reference q Total only About Correct) :
    PureActRootsKnowThemselves m w About Correct App Ground InPotency := by
  let content (p : B × Set B) := only p.1 p.2
  let app' (a : B) (p : B × Set B) := App a (content p)
  let ground' (a : B) (p : B × Set B) :=
    Ground a (content p) ∧ (givers q Total p.1).Nonempty ∧ givers q Total p.1 ⊆ p.2
  have read : Uptake q Participated Total Has wisdom InPotency trial choose
      Prod.mk app' ground' := by
    intro g x act wise hx hp hg
    obtain ⟨d, h⟩ := hRead g x act wise hx hp hg
    exact ⟨d, fun S hs ok => ⟨(h S hs ok).1, (h S hs ok).2, ⟨g, hg⟩, ok⟩⟩
  have join : Integration Prod.mk app' ground' := by
    intro a x S T s t
    obtain ⟨ha, hb⟩ := hJoin a x S T ⟨s.1, s.2.1⟩ ⟨t.1, t.2.1⟩
    exact ⟨ha, hb, s.2.2.1, Set.subset_inter s.2.2.2 t.2.2.2⟩
  have know := GiverAccess.roots m w q Participated Total Pure Has wisdom InPotency
    Prod.mk (fun p => About (content p)) (fun p => Correct (content p)) app' ground'
    hRecipient hPreserve hPure
    (accessFromDirection q Participated Total Has wisdom InPotency trial choose
      Prod.mk app' ground' hDir hDiff read)
    (fun _ _ _ _ h => h.2) join hReference
  intro g root act
  obtain ⟨p, ha, hc, h, basis⟩ := know g root act
  exact ⟨content p, ha, hc, h, basis.1⟩

end TruthCore.Results.Causality.EndSetting
