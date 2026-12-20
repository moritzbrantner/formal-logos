module

public import TruthCore.Causality.LearningPractice
public import TruthCore.Results.Causality.LearningOrigin.Solution
public import TruthCore.Results.Causality.AcquiredHistoryTransfer.Solution
public import TruthCore.Explanation.InquiryAccuracyRules

@[expose] public section
namespace TruthCore.Results.Causality.LearningPractice
open TruthCore.Causality.LearningOrigin
open TruthCore.Causality.AcquiredHistoryTransfer
open TruthCore.Causality.JointGroups (Exercise)
open TruthCore.Causality.ExerciseContribution (Credit Step)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Explanation.InquiryPresence (Permitted)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (EsseCauseIsActualConcreteGround)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.DirectEsseRootUniquenessAtBeing (GradesToMaximumAtBeing)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Case.Catholicism
open TruthCore.Causality.Grades (GradesFrame)
open TruthCore.Causality.ComponentDependence (DependentComponents)
open TruthCore.Alternatives.NameApplicationTransfer (FullDescriptorExists)
open TruthCore.Causality.RootJudgment
open TruthCore.Causality.CartesianAdequacy (gradesOf)
open TruthCore.Causality.RootPositiveIntellectWillControl (component)
open TruthCore.Causality.LearningPractice
open TruthCore.Causality.LearningPractice.Event
open TruthCore.Case.Catholicism.TransferRole
open TruthCore.Results.Explanation.InquiryPresence (mixed)
open TruthCore.Results.Aquinas.SummaTheologiae.CausalPerfectionTransfer (rival)

private theorem edge {b : Bool} {u v : Event} :
    Step (run b) u v ↔ contributes b u v := by
  constructor
  · rintro ⟨_,_,g,_,eq,h⟩
    change g = v at eq
    exact eq ▸ (show contributes b u g from h)
  · intro h
    have ne : v ≠ drive := by rintro rfl; exact h
    exact ⟨rfl,rfl,v,⟨ne,ne⟩,rfl,h⟩

private theorem earlier (b : Bool) (u v : Event) (h : Step (run b) u v) : stage u < stage v := by
  have link := edge.mp h
  cases v <;> simp [contributes] at link
  all_goals rcases link with (rfl | rfl) <;> decide

private theorem ends (b : Bool) : Terminating (run b) selected :=
  fun _ v _ => (Subrelation.wf (fun h => earlier b _ _ h) (measure stage).wf).apply v

private theorem allEsse (b : Bool) :
    CausesAllInGenus transferAct (frame b).CausesIn false source :=
  rival.1.2.2.2.2.2.1

private theorem only (b : Bool) {c : TransferRole}
    (h : CausesAllInGenus transferAct (frame b).CausesIn false c) : c = source := by
  cases c with
  | source => rfl
  | supporter | recipient | producer =>
    exact (rival.1.2.2.2.2.2.2.1 _ (by decide) (h source (by decide) trivial)).elim

private theorem sit (b : Bool) : Situated (run b) selected (frame b) := by
  rintro a v ⟨rfl,h⟩
  refine ⟨allEsse b, ?_, fun _ _ => trivial⟩
  rcases h with rfl | rfl | rfl <;> exact fun e => by cases e

private theorem targets (b : Bool) :
    TargetCoverage (run b) selected skill transferAct (frame b).CausesIn false := by
  intro a ha x r ne _ _
  have eq := only b ha
  subst a
  cases r
  · exact Or.inl rfl
  right
  cases x with
  | source => exact (ne rfl).elim
  | producer => exact ⟨mastery,⟨rfl,.inl rfl⟩,rfl,rfl,rfl⟩
  | supporter => exact ⟨improvement,⟨rfl,.inr (.inl rfl)⟩,rfl,rfl,rfl⟩
  | recipient => exact ⟨pupil,⟨rfl,.inr (.inr rfl)⟩,rfl,rfl,rfl⟩

private theorem warrant (b : Bool) :
    CreditWarrantsCause (run b) skill (frame b).CausesIn := by
  intro a x r h
  have eq := show true = r by obtain ⟨_,_,_,_,e,_⟩ := h; exact e
  change true = r at eq
  subst r
  exact h

private theorem starts : IndependentStarts (run true) selected (frame true) := by
  rintro a v _ u first ⟨c,ne,h⟩
  have init : ∀ z, ¬ contributes true z u := fun z hit => first.2 z (edge.mpr hit)
  cases u with
  | drive => exact rival.1.2.2.2.2.2.2.1 c ne h
  | coach => exact init drive ⟨rfl,rfl⟩
  | practice => exact init coach rfl
  | mastery => exact init practice rfl
  | feedback => exact init mastery rfl
  | improvement | pupil => exact init drive (.inr rfl)

private theorem fromSource {u v : Event} (h : Relation.TransGen (Step (run false)) u v)
    (hu : bearer u = source) : v = improvement ∨ v = pupil := by
  induction h with
  | @single z e =>
    have link := edge.mp e
    cases u <;> cases z <;> simp_all [bearer, contributes]
  | @tail x y _ e ih =>
    have link := edge.mp e
    rcases ih with rfl | rfl <;> cases y <;> simp_all [contributes]

private theorem missing : ¬ (frame false).CausesIn source producer true := by
  rintro ⟨u,v,hu,hv,_,h⟩
  rcases fromSource h hu with rfl | rfl <;> cases hv

private theorem localSplit (b : Bool) : OriginAlternative (run b) selected (frame b) := by
  rintro a v ⟨rfl, h⟩
  rcases h with rfl | rfl | rfl
  · cases b
    · have co : FirstInput (run false) mastery coach := by
        refine ⟨(Relation.ReflTransGen.single (edge.mpr
          (show contributes false coach practice from rfl))).tail (edge.mpr rfl), ?_⟩
        intro z h
        exact Bool.noConfusion (show false = true from (edge.mp h).2)
      refine Or.inr ⟨⟨coach,co⟩, ?_⟩
      intro t ht
      have noPath (u v : Event) (src : bearer u = source) (dest : bearer v = producer)
          (p : Relation.ReflTransGen (Step (run false)) u v) : False := by
        cases p with
        | refl => exact (by decide : source ≠ producer) (src.symm.trans dest)
        | tail h s => exact missing ⟨u,_,src,dest,rfl,.tail' h s⟩
      have ne : (run false).bearer t ≠ source := fun eq => noPath t mastery eq rfl ht.1
      exact ⟨ne, allEsse false _ ne trivial⟩
    · have a : Step (run true) drive coach := edge.mpr ⟨rfl,rfl⟩
      have c : Step (run true) coach practice := edge.mpr rfl
      exact Or.inl ⟨drive,rfl, ((Relation.TransGen.single a).tail c).tail (edge.mpr rfl)⟩
  · exact Or.inl ⟨drive,rfl,.single (edge.mpr (.inr rfl))⟩
  · exact Or.inl ⟨drive,rfl,.single (edge.mpr (.inr rfl))⟩

private theorem useHistory (b : Bool)
    (h : IndependentStarts (run b) selected (frame b)) : transfer b :=
  AcquiredHistoryTransfer.transferFromCoveredHistories (run b) selected skill
    transferAct (frame b).CausesIn false
    (LearningOrigin.ancestry _ _ _ (localSplit b) h)
    (targets b) (warrant b)

private theorem outputs (b : Bool) :
    (IndependentStarts (run b) selected (frame b) ↔ b = true) ∧
    ((frame b).CausesIn source producer true ↔ b = true) ∧
    (transfer b ↔ b = true) ∧ (description b ↔ b = true) ∧
    (∀ n, names b n ↔ (b = true → n source)) ∧ (sufficient b ↔ b = true) := by
  have initial : b = true → IndependentStarts (run b) selected (frame b) :=
    fun e => e.symm ▸ starts
  have get : b = true → transfer b := fun e => useHistory _ (initial e)
  have link : (frame b).CausesIn source producer true ↔ b = true := by
    refine ⟨?_, fun e => get e source (allEsse b) producer true (by decide)
      (allEsse b producer (by decide) trivial) trivial⟩
    cases b
    · exact fun h => (missing h).elim
    · exact fun _ => rfl
  have tr : transfer b ↔ b = true :=
    ⟨fun h => link.mp (h source (allEsse b) producer true (by decide)
      (allEsse b producer (by decide) trivial) trivial), get⟩
  have top := rival.1.2.2.2.2.1
  have uniq : ∀ x, IsMaximumIn transferAct (transferMore false) false x → x = source := by
    intro x h
    cases x with
    | source => rfl
    | supporter | producer | recipient => exact (h.2 source (by decide)).elim
  have supply (e : b = true) : CausesEveryPerfectionOfOthers transferAct (frame b).CausesIn source :=
    fun x r ne act => get e source (allEsse b) x r ne (allEsse b x ne trivial) act
  have apart : RemoteFromAll component source := fun _ h => by cases h.1
  have desc : description b ↔ b = true := by
    refine ⟨?_, fun e => ⟨source,top,allEsse b,supply e,apart,uniq⟩⟩
    rintro ⟨x,h,_,every,_⟩
    have eq := uniq x h
    subst x
    exact link.mp (every producer true (by decide) trivial)
  have name : ∀ n, names b n ↔ (b = true → n source) := by
    intro n
    refine ⟨fun h e => h source top (allEsse b) (supply e) apart uniq, ?_⟩
    intro h x t a p r u
    exact (uniq x t).symm ▸ h (desc.mp ⟨x,t,a,p,r,u⟩)
  refine ⟨⟨fun h => tr.mp (useHistory b h), initial⟩, link, tr, desc, name, ?_⟩
  refine ⟨?_, fun e n h => ⟨source,(name n).mp h e⟩⟩
  intro every
  obtain ⟨_,h⟩ := every (fun _ => b = true) ((name _).mpr id)
  exact h

private theorem toProducer (b : Bool) : (frame b).CausesIn supporter producer true :=
  ⟨coach,mastery,rfl,rfl,rfl,
    (Relation.TransGen.single (edge.mpr (show contributes b coach practice from rfl))).tail
      (edge.mpr rfl)⟩

private theorem fromProducer (b : Bool) :
    CausesAllInGenus transferAct (frame b).CausesIn true producer := by
  intro x ne _
  cases x with
  | source => exact ⟨mastery,feedback,rfl,rfl,rfl,.single (edge.mpr rfl)⟩
  | supporter => exact ⟨mastery,improvement,rfl,rfl,rfl,.single (edge.mpr (.inl rfl))⟩
  | recipient => exact ⟨mastery,pupil,rfl,rfl,rfl,.single (edge.mpr (.inl rfl))⟩
  | producer => exact (ne rfl).elim

theorem comparison : Comparison := by
  have both (p : Bool → Prop) (h : ∀ b, p b ↔ b = true) :=
    mixed Bool Set.univ p ⟨true,trivial,(h true).mpr rfl⟩
      ⟨false,trivial,fun e => Bool.noConfusion ((h false).mp e)⟩
  refine ⟨fun a => ⟨both transfer (fun b => (outputs b).2.2.1) a,
    both sufficient (fun b => (outputs b).2.2.2.2.2) a⟩, ?_, fun _ _ => Iff.rfl, ?_⟩
  · intro v u
    change (contributes false u v ∨ (v = coach ∧ u = drive ∧ false = false)) ↔
      (contributes true u v ∨ (v = coach ∧ u = drive ∧ true = false))
    cases v <;> simp [contributes]
  intro b
  have root : ActualRoot scene () source := by
    refine ⟨⟨trivial,trivial⟩, fun c h => ?_⟩
    have empty : ¬ transferCause false c source false := by cases c <;> decide
    exact empty h.2.2
  have p := fromProducer b
  refine ⟨⟨trivial,fun _ h => ⟨h,fun _ _ => rfl,rfl⟩⟩, earlier b, ends b, sit b,
    targets b, warrant b, ⟨source,trivial,trivial⟩,
    RootSupplyInterface.wholeRosterOfActualRootExists scene () ⟨source,root⟩,
    ?_, fun _ _ => trivial, fun _ _ _ _ h => ⟨trivial,trivial,h⟩,
    fun _ => ⟨source,rival.1.2.2.2.2.1⟩, fun _ _ _ => trivial, ?_, root,
    toProducer b, p _ (by decide) trivial, p _ (by decide) trivial,
    ⟨drive,pupil,rfl,rfl,rfl,.single (edge.mpr (.inr rfl))⟩,
    ⟨drive,improvement,rfl,rfl,rfl,.single (edge.mpr (.inr rfl))⟩,
    ?_, outputs b⟩
  · intro r x h
    cases r
    · exact rival.1.1 false x h
    · cases x with
      | producer => exact p
      | source | supporter | recipient =>
        exact (h.2 producer (by change transferMore false true producer _; decide)).elim
  · rintro x y ⟨rfl,rfl⟩ _
    exact ⟨source,by decide,allEsse b supporter (by decide) trivial⟩
  · intro greater
    exact (by decide : ¬ transferMore false true supporter producer)
      (greater supporter producer true (by decide) (toProducer b))

end TruthCore.Results.Causality.LearningPractice
