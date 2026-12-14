module

public import TruthCore.Results.Causality.SharedOrigins.Solution
public import TruthCore.Results.Causality.WorldwiseCompositeGround.Solution

/-! Strength of the pairwise sharing rule, and a whole with changing parts. -/
@[expose] public section
namespace TruthCore.Results.Causality.SharedOrigins
open TruthCore.Causality.SharedOrigins
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot ActualGroundingWF)
open TruthCore.Causality.ActualCommonRoot (ActualCommonRootAt)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryConcreteRouteBridge (NecessaryActualRootAt)
open TruthCore.Causality.RootCoexistence (Local)

variable {W B : Type} (m : Profile W B) (u v : W)

/-- When descent is available at every shared bearer, sharing one incoming
edge wherever required is equivalent to a whole shared path for each. -/
theorem sharedChains (wf : ActualGroundingWF m u) :
    Keep m (ActualConcreteGround m) u v ↔
      ∀ x, ActualConcrete m u x → m.ontic.ExistsAt v x →
        ∃ z, ActualRoot m u z ∧ ActualRoot m v z ∧ Relation.ReflTransGen
          (fun y b => ActualConcreteGround m u y b ∧ ActualConcreteGround m v y b) z x := by
  constructor
  · intro h x hx hv
    exact descend m u v _ (fun _ _ h => h.2.1) h ⟨x, hx⟩ hv (wf.apply _)
  · intro h x hx hv incoming
    obtain ⟨z, hu, hz, path⟩ := h x hx hv
    rcases path.cases_tail with rfl | ⟨y, _, edge⟩
    · rcases incoming with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact (hu.2 y hy).elim
      · exact (hz.2 y hy).elim
    · exact ⟨y, edge⟩

/-- Under direct coverage and with a shared starting recipient, both
pair tests amount to having a common root. -/
theorem direct (hu : ActualCommonRootAt m u) (hv : ActualCommonRootAt m v)
    (start : Start m u v) :
    let common := ∃ z, ActualRoot m u z ∧ ActualRoot m v z
    (Keep m (fun t y _ => m.ontic.ExistsAt t y) u v ↔ common) ∧
    (Keep m (ActualConcreteGround m) u v ↔ common) := by
  intro common
  have one (h : Keep m (fun t y _ => m.ontic.ExistsAt t y) u v) : common := by
    obtain ⟨x, hx, _, _, acc⟩ := start
    obtain ⟨z, hzu, hzv, _⟩ := descend m u v _ (fun _ _ h => h) h x hx acc
    exact ⟨z, hzu, hzv⟩
  have both : common → Keep m (ActualConcreteGround m) u v := by
    rintro ⟨z, hzu, hzv⟩ x hx hxv incoming
    obtain ⟨a, _, covers⟩ := hu
    obtain ⟨b, _, there⟩ := hv
    have e : z = a := (covers z hzu.1).resolve_right (hzu.2 a)
    have f : z = b := (there z hzv.1).resolve_right (hzv.2 b)
    subst a b
    have ne : x ≠ z := by
      rintro rfl
      rcases incoming with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact hzu.2 y hy
      · exact hzv.2 y hy
    exact ⟨z, (covers x hx).resolve_left ne, (there x ⟨hx.1, hxv⟩).resolve_left ne⟩
  exact ⟨⟨one, fun h => weaken (both h)⟩, ⟨fun h => one (weaken h), both⟩⟩

open TruthCore.Causality.WorldwiseCompositeGround
open TruthCore.Causality.WorldwiseCompositeGround.Body

/-- The selected whole supports all actual parts and is the sole shared
individual. The pair test holds without comparing a single dependent. -/
theorem wholeCase :
    ReplacementCertificate ∧ Local profile false ∧ NecessaryActualRootAt profile false ∧
    (∀ x, existsAt false x → existsAt true x → x = whole) ∧
    Keep profile (ActualConcreteGround profile) false true ∧
    ¬ Available profile false := by
  have root (w : Bool) : ActualRoot profile w whole :=
    ⟨⟨trivial, trivial⟩, fun y h => WorldwiseCompositeGround.noIncomingWhole w y h.2.2⟩
  have overlap (u v : Bool) (x : Body) (hu : existsAt u x) (hv : existsAt v x) :
      x = whole ∨ u = v := by
    cases x with
    | whole => exact .inl rfl
    | atom c b => exact .inr ((show c = u from hu).symm.trans hv)
  have hl : Local profile false := by
    intro w _
    apply ActualCommonRoot.uniqueRoot
    refine ⟨whole, root w, ?_⟩
    rintro (_ | ⟨c, b⟩) hx
    · exact .inl rfl
    · have eq : c = w := hx.2
      subst c
      exact .inr ⟨trivial, trivial, rfl, b, rfl⟩
  have only (x : Body) (hu : existsAt false x) (hv : existsAt true x) : x = whole :=
    (overlap _ _ x hu hv).resolve_right Bool.false_ne_true
  refine ⟨WorldwiseCompositeGround.checks, hl, ⟨whole, root _, fun _ _ => trivial⟩,
    only, ?_, ?_⟩
  · intro x hx hxv incoming
    have eq := only x hx.2 hxv
    subst x
    rcases incoming with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ((root false).2 y hy).elim
    · exact ((root true).2 y hy).elim
  · intro paths
    refine separated (a := ⟨false, trivial⟩) (b := ⟨true, trivial⟩) ?_ ?_ (paths _ _)
    · intro h
      exact Bool.false_ne_true (congrArg Subtype.val h)
    · rintro a b ⟨⟨⟨x, hx⟩, hv, ⟨y, hy⟩, _⟩, _⟩
      apply Subtype.ext
      apply (overlap a.val b.val x hx.2 hv).resolve_left
      rintro rfl
      exact (root _).2 y hy

open TruthCore.Causality.RetainedGround.Model (table)
open TruthCore.Causality.ClosedGroundingRoots.Control (limitGrounder)
open TruthCore.Causality.RootCoexistence.Model (demotion)
open TruthCore.Causality.RetainedGround (Retention)
open TruthCore.Causality.ActualRootUniqueness (UniqueActualRootAt)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)

/-- Change only the identity of the root above the existing bottomless
chain. Both worlds have direct coverage by their respective roots. -/
def varying : Profile Bool (Bool ⊕ Nat) :=
  let view : Bool ⊕ Nat → Option Nat := Sum.elim (fun _ => none) some
  table (fun w => Sum.elim (· = w) (fun _ => True))
    (fun y x => limitGrounder.grounds () (view y) (view x))

theorem endless :
    (∀ v, ActualCommonRootAt varying v) ∧ Local varying false ∧
    (∀ v n, ActualConcreteGround varying v (.inr (n+1)) (.inr n)) ∧
    Keep varying (ActualConcreteGround varying) false true ∧
    ¬ Start varying false true ∧ ¬ NecessaryActualRootAt varying false := by
  have root (v) : ActualRoot varying v (.inl v) := by
    refine ⟨⟨trivial, rfl⟩, ?_⟩
    rintro y ⟨_, _, _, _, h⟩
    rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact h rfl
    · cases h
  have common (v) : ActualCommonRootAt varying v := by
    refine ⟨_, root v, ?_⟩
    rintro (b | n) hx
    · exact .inl (congrArg Sum.inl hx.2)
    · exact .inr ⟨trivial, rfl, rfl, trivial, Or.inl ⟨rfl, Option.some_ne_none _⟩⟩
  have hl : Local varying false := fun v _ => ActualCommonRoot.uniqueRoot _ _ (common v)
  have next (v n) : ActualConcreteGround varying v (.inr (n+1)) (.inr n) :=
    ⟨trivial, trivial, trivial, trivial, Or.inr ⟨n, rfl, rfl⟩⟩
  have keep : Keep varying (ActualConcreteGround varying) false true := by
    rintro (b | n) hx hv _
    · exact (Bool.false_ne_true ((show b = false from hx.2).symm.trans hv)).elim
    · exact ⟨_, next false n, next true n⟩
  have neg : ¬ NecessaryActualRootAt varying false := by
    rintro ⟨z, hz, all⟩
    obtain ⟨_, _, uniq⟩ := hl false trivial
    have e := (uniq z hz).trans (uniq _ (root false)).symm
    subst z
    exact Bool.false_ne_true (all true trivial)
  refine ⟨common, hl, next, keep, ?_, neg⟩
  intro start
  obtain ⟨z, hz, hv⟩ := (direct varying false true (common _) (common _) start).2.mp keep
  apply neg
  exact ⟨z, hz, fun v _ => by cases v; exact hz.1.2; exact hv.1.2⟩

/-- Add one fixed recipient below the root which acquires a ground in
the demotion profile. -/
def extended : Profile Bool (Option Bool) :=
  table (fun v x => x = none ∨ ∃ b, x = some b ∧ demotion.ontic.ExistsAt v b)
    (fun y x => (y = some false ∧ x = none) ∨ (y = some true ∧ x = some false))

theorem secondSide :
    Local extended true ∧ Start extended false true ∧ Retention extended false ∧
    ¬ Keep extended (fun v y _ => extended.ontic.ExistsAt v y) false true ∧
    ¬ NecessaryActualRootAt extended true := by
  have facts : Local extended true ∧ Retention extended false ∧
      ¬ Keep extended (fun v y _ => extended.ontic.ExistsAt v y) false true ∧
      ¬ NecessaryActualRootAt extended true := by
    simp [Local, UniqueActualRootAt, Retention, Keep, ActualRoot, ActualConcrete,
      ActualConcreteGround, NecessaryActualRootAt, NecessaryAt, extended,
      demotion, table, Option.exists, Bool.forall_bool, Bool.exists_bool]
  refine ⟨facts.1, ?_, facts.2⟩
  have sup (v : Bool) : ActualConcreteGround extended v (some false) none := by
    have ex : extended.ontic.ExistsAt v (some false) := Or.inr ⟨false, rfl, Or.inr rfl⟩
    exact ⟨trivial, ex, ex, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨⟨none, trivial, Or.inl rfl⟩, Or.inl rfl, ⟨_, sup false⟩,
    ⟨_, sup true⟩, .intro _ ?_⟩
  rintro ⟨y, _⟩ ⟨_, _, ⟨rfl, _⟩ | ⟨_, h⟩⟩
  · refine .intro _ ?_
    rintro ⟨z, hz⟩ ⟨_, _, ⟨_, h⟩ | ⟨rfl, _⟩⟩
    · cases h
    · simp [ActualConcrete, extended, demotion, table] at hz
  · cases h

/-- Allow the two slots to vary independently. In each world this
permutation labels the active atoms as the two atoms of the original
false world. Identity across worlds is still equality of Body *before*
the permutation. -/
def localBody (w : Bool × Bool) : Body → Body
  | whole => whole
  | atom c i => atom (xor c (if i then w.1 else w.2)) i

theorem twice (w : Bool × Bool) : Function.Involutive (localBody w) := by
  rintro (_ | ⟨c, i⟩)
  · rfl
  · rcases w with ⟨a, b⟩
    cases a <;> cases b <;> cases c <;> cases i <;> rfl

def mixed : Profile (Bool × Bool) Body where
  ontic := {
    frame := ⟨fun _ _ => True⟩
    ExistsAt := fun w x => existsAt false (localBody w x)
    Causes := fun w y x => support false (localBody w y) (localBody w x) }
  concrete := profile.concrete
  grounds := fun w y x => support false (localBody w y) (localBody w x)

private theorem covers (w : Bool × Bool) :
    ActualRoot mixed w whole ∧
      ∀ x, ActualConcrete mixed w x → x = whole ∨ ActualConcreteGround mixed w whole x := by
  refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
  · intro y hy
    exact WorldwiseCompositeGround.noIncomingWhole false (localBody w y) hy.2.2
  · intro x hx
    have ex : existsAt false (localBody w x) := hx.2
    cases e : localBody w x with
    | whole => exact .inl ((twice w).injective e)
    | atom c i =>
      rw [e] at ex
      have h : c = false := ex
      subst c
      exact .inr ⟨trivial, trivial, rfl, i, e⟩

private theorem mixedStep (a b : Bool × Bool) (x : Body)
    (hx : x ≠ whole) (ha : mixed.ontic.ExistsAt a x) (hb : mixed.ontic.ExistsAt b x) :
    Start mixed a b ∧ Keep mixed (ActualConcreteGround mixed) a b := by
  have supplier (w) (h : mixed.ontic.ExistsAt w x) :=
    ((covers w).2 x ⟨trivial, h⟩).resolve_left hx
  have start : Start mixed a b := by
    refine ⟨⟨x, trivial, ha⟩, hb, ⟨_, supplier a ha⟩, ⟨_, supplier b hb⟩, .intro _ ?_⟩
    rintro ⟨y, _⟩ ⟨hy, _⟩
    have eq : y = whole := (twice a).injective hy
    subst y
    refine .intro _ ?_
    exact fun z hz => ((covers a).1.2 z.val ⟨z.property.1, z.property.2, hz⟩).elim
  exact ⟨start, (direct mixed a b ⟨whole, covers a⟩ ⟨whole, covers b⟩ start).2.mpr
    ⟨whole, (covers a).1, (covers b).1⟩⟩

/-- At each world take the local order and support from the original
false world via the permutation. Endpoints share no proper part.
Mixed cohorts now admit the full active route. -/
theorem mixedWhole :
    let w := (false, false)
    (∀ v, Function.Bijective (localBody v)) ∧
    (∀ v i, ∃ x, localBody v x = atom false i ∧
      actualProperPart false (localBody v x) whole ∧ ActualConcreteGround mixed v whole x) ∧
    (∀ x, mixed.ontic.ExistsAt w x → mixed.ontic.ExistsAt (true, true) x → x = whole) ∧
    Local mixed w ∧ Active mixed w ∧ NecessaryActualRootAt mixed w := by
  intro w
  have hl : Local mixed w :=
    fun v _ => ActualCommonRoot.uniqueRoot mixed v ⟨whole, covers v⟩
  have ha : Active mixed w := by
    intro a b
    let mid := (a.val.1, b.val.2)
    refine .trans _ ⟨mid, trivial⟩ _
      (.rel _ _ (mixedStep a.val mid (.atom a.val.1 true) (by intro h; cases h) ?_ ?_))
      (.rel _ _ (mixedStep mid b.val (.atom b.val.2 false) (by intro h; cases h) ?_ ?_))
    all_goals simp [mixed, mid, localBody, existsAt]
  refine ⟨fun v => (twice v).bijective, ?_, ?_, hl, ha,
    necessary _ _ trivial hl (available _ _ ha)⟩
  · intro v i
    refine ⟨localBody v (atom false i), twice v _, ?_,
      ⟨trivial, trivial, rfl, i, twice v _⟩⟩
    rw [twice v _]
    exact (WorldwiseCompositeGround.checks.2.2.1 false i).1
  · rintro (_ | ⟨c, i⟩)
    · exact fun _ _ => rfl
    · cases c <;> cases i <;> simp [mixed, localBody, existsAt, w]

open TruthCore.Causality.CausalPowerConcreteness (IntendedProfile P2At P3At)

/-- Pull the original power assignment back along the local bijections.
P2 must be checked afresh because the alternative worlds have changed. -/
theorem mixedPower :
    (∃ p : IntendedProfile (Bool × Bool) Body, p.underlying = mixed ∧
      (∀ x, ¬ p.abstract x) ∧ (∀ v x, p.hasCausalPower v x ↔ x = whole) ∧
      ∀ v, P2At p v ∧ P3At p v) ∧
    ¬ ∃ x, (∃ v, actualProperPart false (localBody v x) whole) ∧
      NecessaryAt mixed.ontic (false, false) x := by
  obtain ⟨⟨o, abs, power, disj, pe, ce, ep, pc⟩, eq, noAbs, only, laws⟩ :=
    WorldwiseCompositeGround.checks.1
  change o = profile at eq
  subst o
  refine ⟨⟨{
    underlying := mixed
    abstract := abs
    hasCausalPower := fun v x => power false (localBody v x)
    disjoint := disj
    powerExists := fun _ _ h => pe false _ h
    causalEndpoints := fun _ _ _ h => ce false _ _ h
    exerciseHasPower := fun _ _ _ h => ep false _ _ h
    powerConcrete := fun _ _ _ => trivial }, rfl, noAbs, ?_, ?_⟩, ?_⟩
  · intro v x
    exact (only false (localBody v x)).trans
      ⟨fun h => (twice v).injective h, fun h => congrArg (localBody v) h⟩
  · intro v
    refine ⟨?_, InvImage.wf (localBody v) (show WellFounded (profile.grounds false) from
      (laws false).2)⟩
    rintro x hc hx ⟨_, t, _, absent⟩
    rcases (covers v).2 x ⟨hc, hx⟩ with rfl | edge
    · exact (absent trivial).elim
    · exact ⟨whole, edge⟩
  · rintro ⟨x, ⟨v, _, proper⟩, always⟩
    have eq := mixedWhole.2.2.1 x (always _ trivial) (always _ trivial)
    exact proper (congrArg (localBody v) eq)

end TruthCore.Results.Causality.SharedOrigins
