module

public import TruthCore.Results.Causality.DerivativeJointPower.Solution
public import TruthCore.Explanation.ExplanatoryClosure
public import TruthCore.Causality.ConcreteRootAccess
public import TruthCore.Causality.BorrowedRegionEntry

/-! # Existential inputs of native exercises and constituted wholes (#1724)

Analyst formulation, attribution deferred. Promoted from the #2317 scratch
file (`Scratch/q44-borrowed-supply/ConstitutiveSupply.lean`) for reuse by
#2316; its declarations are ordinary library helpers, not registered results
(see docs/notes/explanatory-closure-745.md). `noFullSupplyInCut` now follows
from the general entry lemma of `BorrowedRegionEntry`, and
`mixedEntryOfFullSupply` is its generalization without the trap condition. Uses the same mixed existence/exercise token
convention as ExistentialSelfActualization, and the existing Groups,
FullSupply and RootAccess. No global well-foundedness or temporal order.
A native exercise may have no productive contributors; its bearer's
actuality can still be a required enabler. No actual supply or metaphysical
adequacy follows from this accounting syntax.
-/

@[expose] public section

namespace TruthCore.Causality.ConstitutiveSupply

open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply Trap)
open TruthCore.Results.Causality.DerivativeJointPower (trap_obstruction)
open TruthCore.Explanation.ExplanatoryClosure (allMembers FullSupply)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround GroundAncestor)
open TruthCore.Causality.ConcreteRootAccess (RootAccess)
open TruthCore.Logic (ExcludedMiddle)
open TruthCore.Causality.BorrowedRegionEntry (Entry noEntryOfTrap noSupplyOfNoEntry entryOfSupply)
open TruthCore.Causality.ProductiveDeletion (SuppliedStep)

def subject {B E : Type} (bearer : E → B) : Sum B E → B :=
  Sum.elim id bearer

/-- The receiving region includes its bearers' existence tokens and their
exercise tokens. A whole may be included when its actuality is in that
region; this is not an assumption that all composites are received. -/
def mixedCut {B E : Type} (bearer : E → B) (D : Set B) : Set (Sum B E) :=
  {t | subject bearer t ∈ D}

/-- A native exercise needs its bearer's existence token, even if its own
productive contributors are empty. Assuming no token whose subject is in D is
a stop (`hStop`) and each existence alternative within D needs some token of
D (`hExist`), the mixed cut is a trap. All required members are used,
including constitutive/enabling inputs. -/
theorem mixedTrap {B E G : Type} (h : Groups (Sum B E) G)
    (Stop : Sum B E → Prop) (bearer : E → B) (D : Set B)
    (hStop : ∀ t, subject bearer t ∈ D → ¬ Stop t)
    (hExist : ∀ g b, h.admitted g → h.effect g = .inl b → b ∈ D →
      ∃ t ∈ h.members g, subject bearer t ∈ D)
    (hAct : ∀ g a, h.admitted g → h.effect g = .inr a →
      Sum.inl (bearer a) ∈ h.members g) :
    Trap (allMembers h) Stop (mixedCut bearer D) := by
  constructor
  · intro t ht
    exact hStop t ht
  · intro g hg hd
    change h.admitted g at hg
    change subject bearer (h.effect g) ∈ D at hd
    cases he : h.effect g with
    | inl b =>
      have hb : b ∈ D := by simpa [he, subject] using hd
      exact hExist g b hg he hb
    | inr a =>
      have ha : bearer a ∈ D := by simpa [he, subject] using hd
      exact ⟨Sum.inl (bearer a), hAct g a hg he, ha⟩

/-- Consequence of the trap condition through the general entry lemma (a
trap has no independent entry), not an independent foundation axiom. The cut
may contain arbitrary cycles or infinitely many bearers. -/
theorem noFullSupplyInCut {B E G : Type} (h : Groups (Sum B E) G)
    (Stop : Sum B E → Prop) (bearer : E → B) (D : Set B)
    (hStop : ∀ t, subject bearer t ∈ D → ¬ Stop t)
    (hExist : ∀ g b, h.admitted g → h.effect g = .inl b → b ∈ D →
      ∃ t ∈ h.members g, subject bearer t ∈ D)
    (hAct : ∀ g a, h.admitted g → h.effect g = .inr a →
      Sum.inl (bearer a) ∈ h.members g)
    (x : B) (hx : x ∈ D) :
    ¬ FullSupply h Stop (.inl x) :=
  noSupplyOfNoEntry (allMembers h) Stop (mixedCut bearer D)
    (noEntryOfTrap _ _ _ (mixedTrap h Stop bearer D hStop hExist hAct)) (.inl x) hx

/-- Generalization without the trap condition: if a bearer of the receiving
region `D` has full supply, some token whose subject is in `D` (an existence
or an exercise token) is fully supplied by records consuming no token of the
region, and reaches the bearer's existence token along supported steps. No
stop, existence-alternative or own-bearer hypothesis is needed. -/
theorem mixedEntryOfFullSupply {B E G : Type} (h : Groups (Sum B E) G)
    (Stop : Sum B E → Prop) (bearer : E → B) (D : Set B)
    (x : B) (hx : x ∈ D) (hs : FullSupply h Stop (.inl x)) :
    ∃ t, Entry (allMembers h) Stop (mixedCut bearer D) t ∧
      Relation.ReflTransGen (SuppliedStep (allMembers h) Stop) t (.inl x) :=
  entryOfSupply (allMembers h) Stop (mixedCut bearer D) hx hs

/-- An admitted existence group has no contributor exercise whose bearer is
an actual concrete ground of its effect in the selected relation.
This diagnoses a missing map, not the falsity of a constitutive account. -/
def UnmappedExistenceGroup {W B E G : Type} (m : Profile W B) (w : W)
    (h : Groups (Sum B E) G) (bearer : E → B) (b : B) : Prop :=
  ∃ g, h.admitted g ∧ h.effect g = .inl b ∧
    ¬ ∃ a : E, Sum.inr a ∈ h.contributors g ∧
      ActualConcreteGround m w (bearer a) b

/-- Either a finite actual concrete root path is obtained, or a particular
actual ancestor (possibly the target) has an unmapped existence group. The
alternatives need not be exclusive. -/
def PathAudit {W B E G : Type} (m : Profile W B) (w : W)
    (h : Groups (Sum B E) G) (bearer : E → B) (x : B) : Prop :=
  RootAccess m w x ∨
    ∃ b, ActualConcrete m w b ∧ GroundAncestor m w b x ∧
      UnmappedExistenceGroup m w h bearer b

/-- Account for the bearer of each exercised contribution. A constitutive
group need not map to the productive relation; if it does not, retain
that exact boundary instead of falsely projecting a causal edge.
Existence stops are assumed (`hStop`) to be actual roots. This theorem does
not validate them or supply FullSupply. -/
theorem rootOrGap {W B E G : Type} (m : Profile W B) (w : W)
    (h : Groups (Sum B E) G) (Stop : Sum B E → Prop)
    (bearer : E → B) (x : B)
    (hStop : ∀ b, Stop (.inl b) → ActualRoot m w b)
    (hNoActStop : ∀ a, ¬ Stop (.inr a))
    (hActual : ∀ g b, h.admitted g → h.effect g = .inl b →
      ActualConcrete m w b)
    (hAct : ∀ g a, h.admitted g → h.effect g = .inr a →
      Sum.inl (bearer a) ∈ h.members g)
    (em : ExcludedMiddle) (hs : FullSupply h Stop (.inl x)) :
    PathAudit m w h bearer x := by
  have audit : ∀ t, Supply (allMembers h) Stop t →
      PathAudit m w h bearer (subject bearer t) := by
    intro t ht
    induction ht with
    | intrinsic t hi =>
      cases t with
      | inl b => exact Or.inl (RootAccess.root (hStop b hi))
      | inr a => exact (hNoActStop a hi).elim
    | joint g hg _ ih =>
      change h.admitted g at hg
      show PathAudit m w h bearer (subject bearer (h.effect g))
      cases he : h.effect g with
      | inl b =>
        have hb := hActual g b hg he
        have result : PathAudit m w h bearer b := by
          rcases em (∃ a : E, Sum.inr a ∈ h.contributors g ∧
              ActualConcreteGround m w (bearer a) b) with hasGiver | noGiver
          · obtain ⟨a, ha, edge⟩ := hasGiver
            have hm : Sum.inr a ∈ (allMembers h).contributors g := Or.inl ha
            rcases ih (.inr a) hm with hr | ⟨z, hz, path, gap⟩
            · exact Or.inl (RootAccess.step hr hb edge)
            · exact Or.inr ⟨z, hz, Relation.ReflTransGen.tail path edge, gap⟩
          · exact Or.inr ⟨b, hb, Relation.ReflTransGen.refl, g, hg, he, noGiver⟩
        exact result
      | inr a =>
        have hm : Sum.inl (bearer a) ∈ (allMembers h).contributors g :=
          hAct g a hg he
        exact ih (.inl (bearer a)) hm
  exact audit (.inl x) hs

/-- If all admitted existence groups have a warranted productive contributor
in the fixed relation, the diagnostic branch is excluded. No assumption
about termination of unchosen support paths is required. -/
theorem rootAccessOfMappedFullSupply {W B E G : Type} (m : Profile W B) (w : W)
    (h : Groups (Sum B E) G) (Stop : Sum B E → Prop)
    (bearer : E → B) (x : B)
    (hStop : ∀ b, Stop (.inl b) → ActualRoot m w b)
    (hNoActStop : ∀ a, ¬ Stop (.inr a))
    (hActual : ∀ g b, h.admitted g → h.effect g = .inl b →
      ActualConcrete m w b)
    (hAct : ∀ g a, h.admitted g → h.effect g = .inr a →
      Sum.inl (bearer a) ∈ h.members g)
    (hGive : ∀ g b, h.admitted g → h.effect g = .inl b →
      ∃ a : E, Sum.inr a ∈ h.contributors g ∧
        ActualConcreteGround m w (bearer a) b)
    (em : ExcludedMiddle) (hs : FullSupply h Stop (.inl x)) :
    RootAccess m w x := by
  rcases rootOrGap m w h Stop bearer x hStop hNoActStop hActual hAct em hs with
    hr | ⟨b, _, _, g, hg, he, noGiver⟩
  · exact hr
  · exact (noGiver (hGive g b hg he)).elim

end TruthCore.Causality.ConstitutiveSupply
