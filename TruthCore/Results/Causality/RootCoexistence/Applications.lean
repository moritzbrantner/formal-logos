module

public import TruthCore.Results.Causality.RootCoexistence.Solution
public import TruthCore.Results.Aquinas.DeEnte.RootInterface.Solution
public import TruthCore.Causality.BruteFoundationDoubling
public import TruthCore.Results.Causality.RootSupplyInterface.Solution
public import TruthCore.Results.Causality.JointSuppliers.Solution
public import TruthCore.Results.Causality.RetainedGround.Applications

@[expose] public section
namespace TruthCore.Results.Causality.RootCoexistence
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualRoot)
open TruthCore.Causality.RootPositiveIntellectWill (ActualRootExistsAt)
open TruthCore.Causality.NecessaryConcreteRouteBridge
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.Causality.RootCoexistence
open TruthCore.Causality.ExistenceActuality (ExistingInActAt)
open TruthCore.Causality.WholeRosterFoundation (WholeRosterNotTrapped)
open TruthCore.Logic.CogitoConcrete (InhabitedConcreteAt)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Latin.Aquinas.DeEnte
open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Results.Aquinas.DeEnte
variable {W B P R : Type}

/-- Profiles may differ. Only equality of the two values for the same
individual, conditional on its presence, has to pass between profiles.
This concerns identity *within* each representation. -/
theorem byIdentity (m : Profile W B) (w : W)
    (p : W → PrimaPars.Question3.Article4.Profile B P R)
    (hPop : ∀ v, v = w ∨ m.ontic.frame.access w v → InhabitedConcreteAt m.ontic m.concrete v)
    (hWhole : ∀ v, v = w ∨ m.ontic.frame.access w v → WholeRosterNotTrapped m v)
    (hEM : ExcludedMiddle)
    (hAct : ∀ v, v = w ∨ m.ontic.frame.access w v →
      ExistingInActAt m.ontic (p v).InAct (p v).esse v)
    (hGround : ∀ v, v = w ∨ m.ontic.frame.access w v →
      EsseCauseIsActualConcreteGround m v (p v).CausesIn (p v).esse)
    (hOther : ∀ v, v = w ∨ m.ontic.frame.access w v → DistinctEsseHasOtherActualCause (p v))
    (hOne : ∀ v, v = w ∨ m.ontic.frame.access w v → AtMostOneEsseIsEssence (p v))
    (hPass : ∀ u, u = w ∨ m.ontic.frame.access w u → ∀ v, m.ontic.frame.access w v →
      ∀ x, m.ontic.ExistsAt u x → m.ontic.ExistsAt v x →
      (p u).esseOf x = (p u).essenceOf x → (p v).esseOf x = (p v).essenceOf x)
    (hTogether : Together m w) :
    Stable m w ∧ Local m w ∧ NecessaryActualRootAt m w := by
  have unique : ∀ v, v = w ∨ m.ontic.frame.access w v → UniqueActualRootAt m v :=
    fun v hv => RootInterface.uniqueActualRootFromDeEnte m v (p v) (hPop v hv)
      (hWhole v hv) hEM (hAct v hv) (hGround v hv) (hOther v hv) (hOne v hv)
  have ident : ∀ v, v = w ∨ m.ontic.frame.access w v →
      ∀ x, ActualRoot m v x → (p v).esseOf x = (p v).essenceOf x :=
    fun v hv x hx => EsseSource.identityOfActualRootFromOtherCause m v (p v) x hx
      hEM (hAct v hv) (hGround v hv) (hOther v hv)
  have stable : Stable m w := by
    intro u hu x hx v hv he
    obtain ⟨y, hy, _⟩ := unique v (Or.inr hv)
    have act := hAct v (Or.inr hv)
    have eq := hOne v (Or.inr hv) x y (act x he) (act y hy.1.2)
      (hPass u hu v hv x hx.1.2 he (ident u hu x hx)) (ident v (Or.inr hv) y hy)
    exact eq.symm ▸ hy
  have there : Local m w := fun v hv => unique v (Or.inr hv)
  obtain ⟨a, ha, _⟩ := unique w (Or.inl rfl)
  exact ⟨stable, there, necessary m w ⟨a, ha⟩ there stable hTogether⟩

open TruthCore.Causality.BruteFoundationDoubling (doubled doubledHasNoNecessary)

/-- Copy any selected grounding structure into two disjoint populations. -/
def copies (m : Profile W B) (w : W) : Profile Bool (Bool × B) :=
  doubled ⟨m.ontic.ExistsAt w, m.concrete, m.grounds w⟩

theorem copyRoot (m : Profile W B) (w : W) (v : Bool) (x : Bool × B) :
    ActualRoot (copies m w) v x ↔ x.1 = v ∧ ActualRoot m w x.2 := by
  constructor
  · intro h
    refine ⟨h.1.2.1, ⟨h.1.1, h.1.2.2⟩, ?_⟩
    intro y hy
    exact h.2 (v, y) ⟨hy.1, ⟨rfl, hy.2.1⟩, rfl, h.1.2.1, hy.2.2⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨h.1.1, hx, h.1.2⟩, fun y hy => h.2 y.2 ⟨hy.1, hy.2.1.2, hy.2.2.2.2⟩⟩

theorem disjoint (m : Profile W B) (w : W) (h : UniqueActualRootAt m w) :
    UniqueActualRootAt (copies m w) false ∧ Local (copies m w) false ∧
    Stable (copies m w) false ∧ ¬ Together (copies m w) false ∧
    ¬ NecessaryActualRootAt (copies m w) false := by
  obtain ⟨x, hx, unique⟩ := h
  have all : ∀ v, UniqueActualRootAt (copies m w) v := by
    intro v
    refine ⟨(v, x), (copyRoot m w v _).mpr ⟨rfl, hx⟩, ?_⟩
    intro y hy
    obtain ⟨tag, orig⟩ := (copyRoot m w v y).mp hy
    exact Prod.ext tag (unique y.2 orig)
  have loc : Local (copies m w) false := fun v _ => all v
  have stable : Stable (copies m w) false := by
    intro u _ a ha v _ hv
    exact (copyRoot m w v a).mpr ⟨hv.1, ((copyRoot m w u a).mp ha).2⟩
  have neg : ¬ NecessaryActualRootAt (copies m w) false := by
    rintro ⟨y, hy, hn⟩
    exact doubledHasNoNecessary ⟨m.ontic.ExistsAt w, m.concrete, m.grounds w⟩
      ⟨y, hy.1.1, hy.1.2, hn⟩
  obtain ⟨y, hy, _⟩ := all false
  exact ⟨all false, loc, stable, fun co =>
    neg (necessary _ _ ⟨y, hy⟩ loc stable co), neg⟩

/-- Lift the principle values as well as the actual bearers. No identity
between distinct copies is assumed. Within one copy all the old equalities
and inequalities of values are preserved. -/
def copiedProfile (p : PrimaPars.Question3.Article4.Profile B P R) (v : Bool) :
    PrimaPars.Question3.Article4.Profile (Bool × B) (Bool × P) R where
  esse := p.esse
  InAct := fun x r => x.1 = v ∧ p.InAct x.2 r
  CausesIn := fun y x r => y.1 = v ∧ x.1 = v ∧ p.CausesIn y.2 x.2 r
  esseOf := fun x => (x.1, p.esseOf x.2)
  essenceOf := fun x => (x.1, p.essenceOf x.2)
  essentialPrinciplesAloneSufficeForEsse := fun x => p.essentialPrinciplesAloneSufficeForEsse x.2

/-- All the local hypotheses used by the identity application and
even unconditional preservation of represented identity survive
doubling. The candidates cannot meet. -/
theorem disjointIdentity (m : Profile W B) (w : W)
    (p : PrimaPars.Question3.Article4.Profile B P R)
    (hPop : InhabitedConcreteAt m.ontic m.concrete w)
    (hWhole : WholeRosterNotTrapped m w)
    (hEM : ExcludedMiddle)
    (hAct : ExistingInActAt m.ontic p.InAct p.esse w)
    (hGround : EsseCauseIsActualConcreteGround m w p.CausesIn p.esse)
    (hOther : DistinctEsseHasOtherActualCause p)
    (hOne : AtMostOneEsseIsEssence p) :
    let a := copies m w
    let q := copiedProfile p
    (∀ v, InhabitedConcreteAt a.ontic a.concrete v ∧ WholeRosterNotTrapped a v ∧
      ExistingInActAt a.ontic (q v).InAct (q v).esse v ∧
      EsseCauseIsActualConcreteGround a v (q v).CausesIn (q v).esse ∧
      DistinctEsseHasOtherActualCause (q v) ∧ AtMostOneEsseIsEssence (q v)) ∧
    (∀ u v x, (q u).esseOf x = (q u).essenceOf x → (q v).esseOf x = (q v).essenceOf x) ∧
    ¬ Together a false ∧ ¬ NecessaryActualRootAt a false := by
  have unique := RootInterface.uniqueActualRootFromDeEnte m w p hPop hWhole hEM
    hAct hGround hOther hOne
  obtain ⟨_, localRoots, _, neg⟩ := disjoint m w unique
  refine ⟨?_, fun _ _ _ h => h, neg⟩
  intro v
  obtain ⟨x, hx, _⟩ := localRoots v trivial
  refine ⟨⟨x, hx.1⟩, RootSupplyInterface.wholeRosterOfActualRootExists _ _ ⟨x, hx⟩,
    fun y hy => ⟨hy.1, hAct _ hy.2⟩, ?_, ?_, ?_⟩
  · intro y z ne hz cause
    have d : y.2 ≠ z.2 :=
      fun h => ne (Prod.ext (cause.1.trans cause.2.1.symm) h)
    have g := hGround y.2 z.2 d ⟨hz.1, hz.2.2⟩ cause.2.2
    exact ⟨g.1, ⟨cause.1, g.2.1⟩, cause.1, cause.2.1, g.2.2⟩
  · rintro z ⟨⟨tag, act⟩, diff⟩
    obtain ⟨y, d, ha, hc⟩ := hOther z.2 ⟨act, fun eq => diff (Prod.ext rfl eq)⟩
    exact ⟨(v, y), fun eq => d (congrArg Prod.snd eq), ⟨rfl, ha⟩, rfl, tag, hc⟩
  · intro y z hy hz ey ez
    exact Prod.ext (hy.1.trans hz.1.symm)
      (hOne _ _ hy.2 hz.2 (congrArg Prod.snd ey) (congrArg Prod.snd ez))

namespace Example
open TruthCore.Causality.JointSuppliers (upstream one)
open TruthCore.Case.Catholicism
open TruthCore.Causality.NecessaryClassicalGodRoot (NecessaryClassicalGodRootAt)
open TruthCore.Causality.NecessaryClassicalGodRootControl (signature potency eternal god)
open TruthCore.Causality.RootPositiveIntellectWillControl
  (prior component matterForm intellect will)
open TruthCore.Explanation.ProducerTransfer (scene)

/-- Use the four roles with a contingent recipient. Unlike the earlier
control profile, only the source has matching values. At true we also
restrict actuality and causation to the surviving individuals. -/
def roles (v : Bool) : PrimaPars.Question3.Article4.Profile
    TransferRole (Bool × TransferRole) Bool where
  esse := false
  InAct := fun x r => if v then x ≠ .recipient else transferAct x r
  CausesIn := fun y x r => if v then
      y ≠ .recipient ∧ x ≠ .recipient ∧ transferCause true y x r
    else transferCause true y x r
  esseOf := fun x => (false, x)
  essenceOf := fun x => (decide (x ≠ .source), x)
  essentialPrinciplesAloneSufficeForEsse := fun _ => False

def composite (x : TransferRole) := x ≠ .source
def infinite (x : TransferRole) := x = .source

/-- Use the new simplicity and infinity assignments in the attribute field. -/
def named : Signature :=
  { signature with
    HasClassicalAttributes :=
      NineClassicalAttributes (IsSimple composite) (IsPerfect transferAct)
        (IsSupremelyGood transferAct transferAct (transferCause true) false)
        (IsTheOneGod god) infinite (IsImmutable potency) eternal intellect will }

theorem identity (v : Bool) (x : TransferRole) :
    (roles v).esseOf x = (roles v).essenceOf x ↔ x = .source := by
  simp [roles]

theorem root (v : Bool) (x : TransferRole) :
    ActualRoot scene v x ↔ x = .source := by
  constructor
  · intro hx
    by_cases h : x = .source
    · exact h
    · exact (hx.2 .source ⟨trivial, Or.inr (by decide), hx.1.2, Or.inl ⟨rfl, h⟩⟩).elim
  · rintro rfl
    refine ⟨⟨trivial, Or.inr (by decide)⟩, ?_⟩
    rintro y ⟨_, _, _, h⟩
    simp [prior, transferCause] at h

theorem actual (v : Bool) :
    ExistingInActAt scene.ontic (roles v).InAct (roles v).esse v := by
  cases v
  · exact fun _ _ => trivial
  · exact fun _ h => h.resolve_left (Ne.symm Bool.false_ne_true)

theorem cause (v : Bool) :
    EsseCauseIsActualConcreteGround scene v (roles v).CausesIn (roles v).esse := by
  intro y x _ hx h
  cases v
  · exact ⟨trivial, Or.inl rfl, hx.2, h⟩
  · exact ⟨trivial, Or.inr h.1, hx.2, h.2.2⟩

theorem other (v : Bool) : DistinctEsseHasOtherActualCause (roles v) := by
  rintro x ⟨act, ne⟩
  have diff : x ≠ .source := fun h => ne ((identity v x).mpr h)
  refine ⟨.source, Ne.symm diff, actual v _ (Or.inr (by decide)), ?_⟩
  cases v
  · exact Or.inl ⟨rfl, diff⟩
  · exact ⟨by decide, act, Or.inl ⟨rfl, diff⟩⟩

/-- Joint interpretation of the modal proof and the classical application.
The local profile at false is used unchanged through both steps. -/
theorem application :
    NecessaryClassicalGodRootAt named scene false (roles false) transferAct potency
      (transferMore true) prior component composite matterForm infinite eternal intellect will ∧
    GodExists named.IsGod := by
  have meeting : Together scene false := by
    intro x hx v _ y hy
    exact ⟨false, trivial, hx.1.2, Or.inl rfl⟩
  have ident := byIdentity scene false roles
    (fun v _ => ⟨.source, ((root v _).mpr rfl).1⟩)
    (fun v _ => RootSupplyInterface.wholeRosterOfActualRootExists scene v
      ⟨.source, (root v _).mpr rfl⟩)
    Classical.em (fun v _ => actual v) (fun v _ => cause v) (fun v _ => other v)
    (fun v _ x y _ _ hx hy => ((identity v x).mp hx).trans ((identity v y).mp hy).symm)
    (fun _ _ _ _ _ _ _ h => h) meeting
  obtain ⟨old, actPrior, notBoth, _, etern, naming, converse, _⟩ :=
    (NecessaryClassicalGodRootControl.checks Classical.em).2.1
  obtain ⟨_, _, _, _, _, _, grades, being, preexist, good, transfer, _, _, _,
    noComponent, cognition, volition⟩ := old
  -- Exercise rows and composition use only the unchanged actual fields
  -- InAct, CausesIn and esse. Check them against the new profile directly.
  obtain ⟨isolate, _, retain, inter, _⟩ := JointSuppliers.tests.1
  have join := JointSuppliers.joining (roles false) (upstream (roles false))
    (one (roles false)) isolate (fun _ y hy _ _ h => ⟨y, hy, h (some y) rfl⟩) retain inter
  obtain ⟨exclude, compose, connect, _⟩ := MaximumCausation.tests.1
  have genus := MaximumCausation.universal (roles false) (transferMore true)
    exclude compose connect join
  have desc := RootDescription.ofRoot scene false (roles false) transferAct potency
    (transferMore true) prior component composite matterForm infinite eternal intellect will
    ident.2.2 Classical.em genus (actual false) (cause false) grades being preexist good transfer
    (fun _ h => ⟨.source, Ne.symm h, Or.inl ⟨rfl, h⟩⟩)
    (fun x => ⟨fun h => by rw [show x = .producer from h]; unfold composite; decide,
      fun ne h => ne ((identity false x).mpr h)⟩)
    (fun _ _ _ h => ⟨trivial, Or.inl rfl, Or.inl rfl, h⟩)
    noComponent cognition volition actPrior notBoth
    (fun x => (identity false x).mp) etern
  have result := RootDescription.identify named scene false (roles false) transferAct potency
    (transferMore true) prior component composite matterForm infinite eternal intellect will
    desc Classical.em genus (cause false) naming converse
    (fun _ a b c d e f g h i => ⟨a, b, c, d, e, f, g, h, i⟩)
  exact ⟨result, NecessaryClassicalGodRootGodExists.godExists named scene false (roles false)
    transferAct potency (transferMore true) prior component composite matterForm infinite
    eternal intellect will result⟩

end Example
end TruthCore.Results.Causality.RootCoexistence
