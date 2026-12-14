module

public import TruthCore.Causality.EpisodeDecision
public import TruthCore.Results.Causality.EpisodeGround.Solution
public import TruthCore.Results.Explanation.InquiryPresence.Solution

@[expose] public section
namespace TruthCore.Results.Causality.EpisodeDecision
open TruthCore.Causality.EpisodeDecision
open TruthCore.Causality.EpisodeGround
open TruthCore.Causality.EpisodeGround.Control
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (restrictGenus)
open TruthCore.Explanation.InquiryPresence (AssentRequired Permitted)
open TruthCore.Latin.Aquinas.SummaTheologiae

theorem decideCases : Decision := by
  obtain ⟨em, common, _, grounded, _, notGrounded, facts, _, empty⟩ := EpisodeGround.tests
  obtain ⟨yes, mixed, _⟩ := TruthCore.Results.Explanation.InquiryPresence.inquiry
  have narrow : credited.Nonempty := ⟨(true, true, true), rfl⟩
  have wide : eitherSource.Nonempty := ⟨(true, true, true), Or.inl rfl⟩
  have transfers : ∀ s ∈ credited, Transfer (grades s) := by
    rintro ⟨f, a, b⟩ (ha : a = true)
    subst a
    cases b
    · exact (facts f).2.2.1.1
    · exact (facts f).2.1
  have naming (s : Case) (hs : s ∈ credited) : NamingSuffices (grades s) part := by
    obtain ⟨⟨_, _, _, root, _⟩, shared⟩ := common s.1
    obtain ⟨prior, genus, existing, approach, being, parts, _, _, safe, _⟩ := shared s.2.1 s.2.2
    exact fun label h => EpisodeGround.godExists (scene s.1) true (grades s) part label
      root em prior (restrictGenus _ _ _ _ genus) existing safe approach being
      (transfers s hs) parts h
  refine ⟨(yes _ _ _ wide).mpr ?_, mixed _ _ _ ?_ ?_, mixed _ _ _ ?_ ?_,
    (yes _ _ _ narrow).mpr transfers, (yes _ _ _ narrow).mpr naming,
    mixed _ _ _ ?_ ?_, mixed _ _ _ ?_ ?_⟩
  · intro s _
    obtain ⟨_, _, _, _, _, _, _, _, safe, _⟩ := (common s.1).2 s.2.1 s.2.2
    exact safe
  · exact ⟨(true, true, true), rfl, grounded true true⟩
  · exact ⟨(false, true, true), rfl, notGrounded⟩
  · exact ⟨(true, true, true), rfl, (facts true).1⟩
  · exact ⟨(true, true, false), rfl, (facts true).2.2.1.2⟩
  · exact ⟨(true, true, true), Or.inr rfl, (facts true).2.1⟩
  · exact ⟨(true, false, true), Or.inr rfl, (facts true).2.2.2.1⟩
  · exact ⟨(true, true, true), Or.inr rfl, naming (true, true, true) rfl⟩
  · exact ⟨(true, false, true), Or.inr rfl, fun h => empty.2 (h _ empty.1)⟩

theorem omission : Omission := by
  unfold Omission
  intro parts label
  have root : ActualRoot two () false := ⟨⟨trivial, trivial⟩, fun _ h => h.2.2⟩
  have top (b : Bool) : IsMaximumIn tie.InAct tie.MoreIn tie.esse b :=
    ⟨trivial, fun _ h => h⟩
  have genus : MaximumInGenusCausesAllInGenusReading tie.InAct tie.MoreIn tie.CausesIn :=
    fun _ _ _ _ ne _ => Ne.symm ne
  have fail : ¬ NecessaryRootUncaused two () tie :=
    fun h => h false root (fun _ _ => trivial) true (by decide) (Ne.symm Bool.false_ne_true)
  refine ⟨Classical.em, ⟨false, root.1⟩,
    RootSupplyInterface.wholeRosterOfActualRootExists two () ⟨false, root⟩,
    ?_, ⟨false, root, fun _ _ => trivial⟩, fun _ _ _ h => h.elim,
    genus, restrictGenus _ _ _ _ genus, fun _ _ => trivial, fun _ => ⟨false, top false⟩,
    fun _ _ _ => trivial, fun _ _ _ _ _ h _ => h, fun _ _ h => h.elim, ?_,
    fail, fun h => fail (EpisodeGround.protectedRoot two () tie h), fun ⟨_, h⟩ => h⟩
  · rintro _ _ _ ⟨_, _, _, h⟩
    exact (h trivial).elim
  · intro n _ _ _ _ unique
    exact Bool.false_ne_true ((unique false (top false)).trans (unique true (top true)).symm)

end TruthCore.Results.Causality.EpisodeDecision
