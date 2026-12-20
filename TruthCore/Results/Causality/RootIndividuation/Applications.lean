module

public import TruthCore.Results.Causality.RootIndividuation.Solution
public import TruthCore.Results.Causality.RootCoexistence.Applications

@[expose] public section
namespace TruthCore.Results.Causality.RootIndividuation
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootIndividuation
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.ConstitutiveNatureUniqueness (ConstitutiveContentComplete)
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Results.Causality.RootCoexistence (copies copyRoot disjoint copiedProfile)
variable {W B P R D : Type}

/-- Any proposed content on the original principles pulls back to
matching content on the copies. Add one test for the copy bit and even
one match at the other world is impossible. The copy bit is bookkeeping,
not a demonstrated intrinsic determination. -/
theorem copyTest (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (basis : B → P) (content : P → D → Prop)
    (unique : UniqueActualRootAt m w)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : GodSuppositumIsNatureReading (ActualRoot m w) basis p.essenceOf)
    (ident : ∀ x, ActualRoot m w x → p.esseOf x = p.essenceOf x) :
    let a := copies m w
    let b := fun x : Bool × B => (x.1, basis x.2)
    let n := (copiedProfile p false).essenceOf
    let old := fun q : Bool × P => content q.2
    let extra := fun q : Bool × P => Option.rec (motive := fun _ : Option D => Prop)
      (q.1 = true) (fun d => content q.2 d)
    (∀ v x, ActualRoot a v x →
      (copiedProfile p v).esseOf x = (copiedProfile p v).essenceOf x) ∧
    IndividuatingBasisIsIncommunicableReading b ∧ Basis a false b n ∧
    Matches a false n old ∧ ¬ Separates a false n old ∧
    ¬ Matches a false n extra ∧
    (ConstitutiveContentComplete content → ConstitutiveContentComplete extra) ∧
    ¬ NecessaryActualRootAt a false := by
  obtain ⟨_, _, _, _, neg⟩ := disjoint m w unique
  obtain ⟨x, hx, _⟩ := unique
  have root (v : Bool) := (copyRoot m w v (v, x)).mpr ⟨rfl, hx⟩
  refine ⟨fun v y hy => Prod.ext rfl (ident _ ((copyRoot m w v y).mp hy).2),
    fun _ _ h => Prod.ext (congrArg (@Prod.fst Bool P) h) (individual _ _ (congrArg Prod.snd h)),
    fun v _ y hy => Prod.ext rfl (adapter _ ((copyRoot m w v y).mp hy).2),
    ?_, ?_, ?_, ?_, neg⟩
  · intro y hy v _
    exact ⟨(v, y.2), (copyRoot m w v _).mpr ⟨rfl, ((copyRoot m w _ y).mp hy).2⟩,
      fun _ => Iff.rfl⟩
  · intro h
    exact Bool.false_ne_true (congrArg Prod.fst (h (false, x) true (true, x)
      ⟨rfl, root false, trivial, root true, fun _ => Iff.rfl⟩))
  · intro h
    obtain ⟨y, hy, same⟩ := h (false, x) (root false) true trivial
    exact Bool.false_ne_true ((same none).mpr ((copyRoot m w true y).mp hy).1)
  · intro complete q r same
    apply Prod.ext
    · have h : q.1 = true ↔ r.1 = true := same none
      cases hq : q.1 <;> cases hr : r.1 <;> simp [hq, hr] at h ⊢
    · exact complete q.2 r.2 (fun d => same (some d))

open TruthCore.Case.Catholicism (TransferRole)
open TruthCore.Explanation.ProducerTransfer (scene)
open TruthCore.Results.Causality.RootCoexistence.Example (root roles)

/-- Apply the content comparison to the same four-role interpretation as the
classical application. The nature value’s second projection distinguishes the
candidate. Root characterization is already supplied by that example. -/
theorem exampleRoutes :
    let nature := (roles false).essenceOf
    let content := fun p : Bool × TransferRole => p.1 = false
    Basis scene false nature nature ∧
    Matches scene false nature (fun p (_ : Unit) => content p) ∧
    Separates scene false nature (fun p (_ : Unit) => content p) ∧
    NecessaryActualRootAt scene false := by
  let n := (roles false).essenceOf
  let content := fun p : Bool × TransferRole => fun _ : Unit => p.1 = false
  have individual : IndividuatingBasisIsIncommunicableReading n :=
    fun _ _ h => congrArg Prod.snd h
  have here := (root false .source).mpr rfl
  have adapter : Basis scene false n n := fun _ _ _ _ => rfl
  have ma : Matches scene false n content := by
    intro x hx v _
    have eq := (root false x).mp hx
    subst x
    exact ⟨.source, (root v _).mpr rfl, fun _ => Iff.rfl⟩
  have sep : Separates scene false n content := by
    rintro x v y ⟨_, hx, _, hy, _⟩
    exact congrArg n (((root _ _).mp hx).trans ((root _ _).mp hy).symm)
  exact ⟨adapter, ma, sep, necessary scene false n n content ⟨.source, here⟩
    individual adapter sep ma⟩

open TruthCore.Causality.RootCoexistence (Local Stable)
open TruthCore.Causality.RootMultiplication (HasLimitingPrinciple UnlimitedBeingsShareNature)
open TruthCore.Causality.RootPurity (ActualRootsWithoutLimitingPrinciple)

/-- The general law about unlimited beings has an extra scope cost.
It follows back if every unlimited individual figures as a root in the
comparison. This coverage premise is only used for the converse. -/
theorem lawCost (m : Profile W B) (w : W) (Composite : B → Prop) (Prior : B → B → Prop)
    (basis nature esse : B → P) (unique : UniqueActualRootAt m w)
    (loc : Local m w) (stable : Stable m w)
    (individual : IndividuatingBasisIsIncommunicableReading basis)
    (adapter : Basis m w basis nature)
    (noLimit : ActualRootsWithoutLimitingPrinciple m w Composite Prior nature esse)
    (further : ThereUnlimited m w Composite Prior nature esse)
    (cover : ∀ x, ¬ HasLimitingPrinciple Composite Prior nature esse x →
      ∃ v, (v = w ∨ m.ontic.frame.access w v) ∧ ActualRoot m v x) :
    UnlimitedBeingsShareNature Composite Prior nature esse ↔ NecessaryActualRootAt m w := by
  have cmp := RootCoexistence.comparison W B m w unique loc
  obtain ⟨r, hr, only⟩ := unique
  refine ⟨fromUnlimited m w Composite Prior basis nature esse ⟨r, hr⟩ individual
    adapter noLimit further, ?_⟩
  intro necessaryRoot
  obtain ⟨n, hn, always⟩ := cmp.1.mp ⟨stable, (cmp.2 stable).mpr necessaryRoot⟩
  have eq (x : B) (h : ¬ HasLimitingPrinciple Composite Prior nature esse x) : x = n := by
    obtain ⟨v, hV, hx⟩ := cover x h
    rcases hV with rfl | hv
    · exact (only x hx).trans (only n hn).symm
    · obtain ⟨_, _, one⟩ := loc v hv
      exact (one x hx).trans (one n (always v hv)).symm
  exact fun x y hx hy => congrArg nature ((eq x hx).trans (eq y hy).symm)

open TruthCore.Causality.PureActRoot.Control (oneRoot)

/-- A dependent outside the comparison need not have a represented
limit without a bridge from grounds to priority or to composition. -/
theorem extraIndividual :
    UniqueActualRootAt oneRoot () ∧ Local oneRoot () ∧ Stable oneRoot () ∧
    IndividuatingBasisIsIncommunicableReading (id : Bool → Bool) ∧
    Basis oneRoot () id id ∧
    ActualRootsWithoutLimitingPrinciple oneRoot () (fun _ => False) (fun _ _ => False) id id ∧
    ThereUnlimited oneRoot () (fun _ => False) (fun _ _ => False) id id ∧
    NecessaryActualRootAt oneRoot () ∧
    ¬ UnlimitedBeingsShareNature (fun _ : Bool => False) (fun _ _ => False) id id := by
  obtain ⟨unique, adapter, _, _, _, present⟩ := tests.2
  obtain ⟨_, _, _, _, none, noCommon, individual, _⟩ := tests.1
  have clear (x : Bool) := none x x
    (show ActualRoot TruthCore.Causality.RetainedGround.Model.swap x x from
      ⟨⟨trivial, rfl⟩, fun _ h => h.2.2.2.2⟩)
  exact ⟨unique, fun _ _ => unique, fun _ _ _ h _ _ _ => h, individual, adapter,
    fun x _ => clear x, fun _ _ => ⟨true, PureActRoot.oneRootTrue, clear true⟩,
    present, noCommon⟩

open TruthCore.Results.Causality.RootCoexistence.Example (composite identity)
open TruthCore.Causality.RootPositiveIntellectWillControl (prior)
open TruthCore.Case.Catholicism (transferCause)

/-- The same scene also admits the route via the absence of limits.
The comparison evaluates one fixed priority assignment on candidates. -/
theorem exampleUnlimited :
    let n := (roles false).essenceOf
    let e := (roles false).esseOf
    ActualRootsWithoutLimitingPrinciple scene false composite prior n e ∧
    ThereUnlimited scene false composite prior n e ∧
    UnlimitedBeingsShareNature composite prior n e ∧
    NecessaryActualRootAt scene false := by
  let n := (roles false).essenceOf
  let e := (roles false).esseOf
  have clear : ¬ HasLimitingPrinciple composite prior n e .source := by
    rintro (h | h | ⟨_, _, h⟩)
    · exact h rfl
    · exact h ((identity false _).mpr rfl)
    · simp [prior, transferCause] at h
  have only (x : TransferRole) (h : ¬ HasLimitingPrinciple composite prior n e x) :
      x = .source := by
    by_cases hx : x = .source
    · exact hx
    · exact (h (Or.inl hx)).elim
  have here : ActualRootsWithoutLimitingPrinciple scene false composite prior n e :=
    fun x hx => ((root false x).mp hx).symm ▸ clear
  have further : ThereUnlimited scene false composite prior n e :=
    fun v _ => ⟨.source, (root v _).mpr rfl, clear⟩
  have common : UnlimitedBeingsShareNature composite prior n e :=
    fun x y hx hy => congrArg n ((only x hx).trans (only y hy).symm)
  exact ⟨here, further, common, fromUnlimited scene false composite prior n n e
    ⟨.source, (root false _).mpr rfl⟩ (fun _ _ h => congrArg Prod.snd h)
    exampleRoutes.1 here further common⟩

end TruthCore.Results.Causality.RootIndividuation
