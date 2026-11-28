module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic
public import TruthCore.Latin.Aquinas.SummaTheologiae.PrimaPars.Question5.Article1
public import TruthCore.Logic.StrengthComparison

/-!
# The experience machine as a test of the q.5 desirability premise

Analyst formulations, attribution deferred (owner direction 2026-11-05 and the
exhibit map of 2026-11-28). The thought experiment is used as a concrete test of
implicit principles: two lives with the same experiential profile, one with real
perfections (achievement, friendship, knowledge of what is) and one without.

Vocabulary. Every definition is generic in a type `Being` of bearers; in the case
its elements are lives, a person living a life, so a perfection of the life is a
perfection of the same bearer whose desirability is assessed. `DesirableIn` and
`PerfectIn` have the roles of the q.5 parameters of
`TruthCore.Latin.Aquinas.SummaTheologiae` (`PerfectIn` in sense PERFECT_1).
`DesirableIn` is read in sense DESIRABLE_1, a bare per-respect parameter
constrained only by the premises that mention it; DESIRABLE_2 (desirable as
having the perfection) and DESIRABLE_3 (desirable for the bearer, the respects
that ground betterness for a subject) are typed below as `DesirabilityAsHaving`
and `DesirabilityPrudential`. Three parameters are new:

* `experience : Being → Profile`: the experiential profile of a bearer, how its
  life is from the inside (DEF "Experiential profile of a life"). It is a
  primitive: nothing here says what a profile contains beyond the fact that two
  lives can share one.
* `BetterFor : Being → Being → Prop`: the life `x` is better for its subject than
  the life `y`, a person-level (prudential) comparison (DEF "Better for its
  subject"). It is distinct from `DesirableIn`; the two are related only by the
  explicit transfer statements below.

Two experientialist theses are separated. Welfare experientialism (the experience
requirement) is about `BetterFor`: no life is better for its subject than another
with the same profile. Experientialism about desirability is about `DesirableIn`:
desirability in each respect factors through the profile (Mathlib
`Function.FactorsThrough`); `experientialism_iff_factor` gives its positive form.
The welfare thesis yields the desirability thesis only through the converse
transfer `SameProfileDifferenceMakesBetter`.

Nothing in this module asserts that any premise is true. The q.5 readings are
those of `Article1`; the case facts, the verdicts and the transfer statements are
open analyst premises.
-/

@[expose] public section

namespace TruthCore.Ethics.ExperienceMachine

open TruthCore.Latin.Aquinas.SummaTheologiae
open TruthCore.Logic.StrengthComparison

/-- DESIRABLE_1: a bare per-respect desirability parameter, constrained only by
the premises that mention it. -/
structure DesirabilityBare (Being Perfection : Type) where
  DesirableIn : Being → Perfection → Prop

/-- DESIRABLE_2: desirability "as having the perfection": a bearer is desirable in
a respect only if it actually has that perfection (the gloss of
DEF-DESIRABLE-IN-A-PERFECTION read as a presupposition). -/
structure DesirabilityAsHaving (Being Perfection : Type) where
  DesirableIn : Being → Perfection → Prop
  Has : Being → Perfection → Prop
  asHaving : ∀ x p, DesirableIn x p → Has x p

/-- Respect dominance: `x` is desirable in every respect in which `y` is, and in
some respect in which `y` is not. -/
def Dominates {Being Perfection : Type}
    (DesirableIn : Being → Perfection → Prop) (x y : Being) : Prop :=
  (∀ q, DesirableIn y q → DesirableIn x q) ∧ ∃ p, DesirableIn x p ∧ ¬ DesirableIn y p

/-- Converse transfer (respect dominance): a life desirable in every respect in
which another is, and in some respect in which the other is not, is better for its
subject. -/
def RespectDominanceMakesBetter {Being Perfection : Type}
    (BetterFor : Being → Being → Prop) (DesirableIn : Being → Perfection → Prop) : Prop :=
  ∀ x y, (∀ q, DesirableIn y q → DesirableIn x q) →
    (∃ p, DesirableIn x p ∧ ¬ DesirableIn y p) → BetterFor x y

/-- DESIRABLE_3: desirability for the bearer, the respects that ground person-level
betterness: every betterness for a subject has a respect of difference, and
respect dominance makes a life better for its subject. -/
structure DesirabilityPrudential (Being Perfection : Type) where
  DesirableIn : Being → Perfection → Prop
  BetterFor : Being → Being → Prop
  grounds : ∀ x y, BetterFor x y → ∃ p, DesirableIn x p ∧ ¬ DesirableIn y p
  dominance : RespectDominanceMakesBetter BetterFor DesirableIn

/-- Experientialism about desirability: a bearer's desirability (DESIRABLE_1) in
each respect is fixed by its experiential profile, so two bearers with the same
profile are desirable in exactly the same respects. Encoded as Mathlib's
`Function.FactorsThrough`: the map `x ↦ DesirableIn x` factors through
`experience`. It is meant for lives of experiencing subjects (the generic
definition does not enforce that) and says nothing about how desirable any profile
is. -/
def ExperientialismReading {Being Perfection Profile : Type}
    (experience : Being → Profile) (DesirableIn : Being → Perfection → Prop) : Prop :=
  Function.FactorsThrough DesirableIn experience

/-- The negation of experientialism about desirability for the given profile and
desirability relation. -/
def ExperientialismFails {Being Perfection Profile : Type}
    (experience : Being → Profile) (DesirableIn : Being → Perfection → Prop) : Prop :=
  ¬ ExperientialismReading experience DesirableIn

/-- Welfare experientialism (the experience requirement): no life is better for its
subject than another life with the same experiential profile. -/
def WelfareExperientialismReading {Being Profile : Type}
    (experience : Being → Profile) (BetterFor : Being → Being → Prop) : Prop :=
  ∀ x y, experience x = experience y → ¬ BetterFor x y

/-- The perfections of bearers are fixed by their experiential profiles. -/
def PerfectionSupervenesOnExperience {Being Perfection Profile : Type}
    (experience : Being → Profile) (PerfectIn : Being → Perfection → Prop) : Prop :=
  Function.FactorsThrough PerfectIn experience

/-- Case fact: the real life and the machine life have the same experiential
profile. -/
def SameExperience {Being Profile : Type}
    (experience : Being → Profile) (real machine : Being) : Prop :=
  experience real = experience machine

/-- Case fact: the real life is perfect (PERFECT_1) in every respect in which the
machine life is, and in the respect `p` in which the machine life is not.
The machine life has no perfection the real life lacks; together with
`SameExperience` this isolates the difference to real perfections. -/
def RealPerfectionsExceed {Being Perfection : Type}
    (PerfectIn : Being → Perfection → Prop) (real machine : Being) (p : Perfection) : Prop :=
  (∀ q, PerfectIn machine q → PerfectIn real q) ∧ PerfectIn real p ∧ ¬ PerfectIn machine p

/-- The stay-out verdict: the real life is better for its subject than the machine
life. -/
def StayOutVerdict {Being : Type}
    (BetterFor : Being → Being → Prop) (real machine : Being) : Prop :=
  BetterFor real machine

/-- The pinned per-respect verdict: the real life is desirable in the case's
respect `p` and the machine life is not. It is not a consequence of the stay-out
verdict with the transfer bridge, which give only some respect of difference. -/
def PinnedStayOutVerdict {Being Perfection : Type}
    (DesirableIn : Being → Perfection → Prop) (real machine : Being) (p : Perfection) : Prop :=
  DesirableIn real p ∧ ¬ DesirableIn machine p

/-- Transfer bridge from person-level welfare to per-respect desirability,
restricted to lives with the same experiential profile: if one such life is better
for its subject than the other, there is a respect in which it is desirable and the
other is not. It leaves out betterness by degree within a shared respect between
same-profile lives. -/
def SameProfileBetterRequiresRespectDifference {Being Perfection Profile : Type}
    (experience : Being → Profile) (BetterFor : Being → Being → Prop)
    (DesirableIn : Being → Perfection → Prop) : Prop :=
  ∀ x y, experience x = experience y → BetterFor x y → ∃ p, DesirableIn x p ∧ ¬ DesirableIn y p

/-- Converse transfer for same-profile lives: a respect in which one is desirable
and the other is not makes one of them better for its subject than the other. With
welfare experientialism it yields experientialism about desirability. -/
def SameProfileDifferenceMakesBetter {Being Perfection Profile : Type}
    (experience : Being → Profile) (BetterFor : Being → Being → Prop)
    (DesirableIn : Being → Perfection → Prop) : Prop :=
  ∀ x y, experience x = experience y → (∃ p, DesirableIn x p ∧ ¬ DesirableIn y p) →
    BetterFor x y ∨ BetterFor y x

/-- Forward half of q.5's "desirable insofar as perfect" (PERFECT_1): whatever is
perfect in a respect is desirable in that respect. -/
def PerfectMakesDesirableReading {Being Perfection : Type}
    (DesirableIn PerfectIn : Being → Perfection → Prop) : Prop :=
  ∀ x p, PerfectIn x p → DesirableIn x p

/-- Backward half of q.5's "desirable insofar as perfect" (PERFECT_1): whatever is
desirable in a respect is perfect in that respect. -/
def DesirableOnlyIfPerfectReading {Being Perfection : Type}
    (DesirableIn PerfectIn : Being → Perfection → Prop) : Prop :=
  ∀ x p, DesirableIn x p → PerfectIn x p

/-- Strength comparison: the biconditional against its forward half, with the
backward half as the proposed difference. No background. -/
def forwardComparison {Being Perfection : Type}
    (DesirableIn PerfectIn : Being → Perfection → Prop) : ComparisonSpec where
  stronger := DesirableInsofarAsPerfectReading DesirableIn PerfectIn
  weaker := PerfectMakesDesirableReading DesirableIn PerfectIn
  delta := DesirableOnlyIfPerfectReading DesirableIn PerfectIn

/-- Strength comparison: the biconditional against its backward half, with the
forward half as the proposed difference. No background. -/
def backwardComparison {Being Perfection : Type}
    (DesirableIn PerfectIn : Being → Perfection → Prop) : ComparisonSpec where
  stronger := DesirableInsofarAsPerfectReading DesirableIn PerfectIn
  weaker := DesirableOnlyIfPerfectReading DesirableIn PerfectIn
  delta := PerfectMakesDesirableReading DesirableIn PerfectIn

/-- The biconditional is exactly its forward half plus its backward half. -/
def ForwardExactDifference : Prop :=
  ∀ (Being Perfection : Type) (DesirableIn PerfectIn : Being → Perfection → Prop),
    Equivalence (forwardComparison DesirableIn PerfectIn)

/-- The biconditional is exactly its backward half plus its forward half. -/
def BackwardExactDifference : Prop :=
  ∀ (Being Perfection : Type) (DesirableIn PerfectIn : Being → Perfection → Prop),
    Equivalence (backwardComparison DesirableIn PerfectIn)

/-- Experientialism in pointwise form. -/
theorem experientialism_iff_pointwise {Being Perfection Profile : Type}
    (experience : Being → Profile) (DesirableIn : Being → Perfection → Prop) :
    ExperientialismReading experience DesirableIn ↔
      ∀ x y, experience x = experience y → ∀ p, (DesirableIn x p ↔ DesirableIn y p) := by
  constructor
  · intro h x y hxy p
    rw [h hxy]
  · intro h x y hxy
    funext p
    exact propext (h x y hxy p)

/-- Experientialism in positive form: some valuation of experiential profiles
fixes desirability in every respect. -/
theorem experientialism_iff_factor {Being Perfection Profile : Type}
    (experience : Being → Profile) (DesirableIn : Being → Perfection → Prop) :
    ExperientialismReading experience DesirableIn ↔
      ∃ value : Profile → Perfection → Prop, ∀ x p, DesirableIn x p ↔ value (experience x) p := by
  unfold ExperientialismReading
  rw [Function.factorsThrough_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x p => by rw [he]; rfl⟩
  · rintro ⟨e, he⟩
    exact ⟨e, funext fun x => funext fun p => propext (he x p)⟩

/-- The comparison certified by result "Experience-machine comparison of
experientialism and q.5 desirability". Every conjunct is quantified over arbitrary
types and relations; `DesirableIn` is a bare parameter (DESIRABLE_1) except where
a conjunct states a further constraint.

1. Positive form of experientialism about desirability.
2. Exact price: a desirability relation satisfying both q.5's biconditional and
   experientialism exists exactly when perfection supervenes on experience.
3. With the case facts holding of two bearers in the domain, q.5's biconditional
   and experientialism are not jointly true.
4. Prediction: q.5's biconditional, the case's perfection facts and respect
   dominance give the stay-out verdict.
5. Prohibition: experientialism, same experience and the same-profile transfer
   bridge exclude the stay-out verdict.
6. Strength split: q.5's biconditional is the conjunction of its two halves.
7. With experientialism and the case facts, the forward half forces a violation of
   the backward half at the machine life, and the backward half forces a violation
   of the forward half at the real life.
8. Re-presentation probe for the refutation: some same-profile pair with the
   stay-out verdict and the same-profile bridge exists exactly when
   experientialism fails.
9. Welfare experientialism is refuted by same experience and the stay-out verdict
   alone.
10. Welfare experientialism meets q.5 only through respect dominance: q.5's
    biconditional, the perfection facts, dominance and same experience exclude it.
11. Welfare experientialism with the converse same-profile transfer gives
    experientialism about desirability.
12. Given the case's perfection facts, the pinned per-respect verdict is exactly the
    forward half at the real life together with the backward half at the machine
    life, at the case's respect.
13. Under the as-having presupposition (DESIRABLE_2) and q.5's perfect-in-act
    reading, the backward half holds.
14. The q.5 derivation of goodness as actuality fails when either half replaces the
    biconditional: each half alone, with the other two q.5 premises, does not
    entail the conclusion. -/
def ExperienceMachineComparison : Prop :=
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (DesirableIn : Being → Perfection → Prop),
    ExperientialismReading experience DesirableIn ↔
      ∃ value : Profile → Perfection → Prop, ∀ x p, DesirableIn x p ↔ value (experience x) p) ∧
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (PerfectIn : Being → Perfection → Prop),
    (∃ DesirableIn : Being → Perfection → Prop,
        DesirableInsofarAsPerfectReading DesirableIn PerfectIn ∧
        ExperientialismReading experience DesirableIn) ↔
      PerfectionSupervenesOnExperience experience PerfectIn) ∧
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (DesirableIn PerfectIn : Being → Perfection → Prop) (real machine : Being) (p : Perfection),
    SameExperience experience real machine → RealPerfectionsExceed PerfectIn real machine p →
      ¬ (DesirableInsofarAsPerfectReading DesirableIn PerfectIn ∧
          ExperientialismReading experience DesirableIn)) ∧
  (∀ (Being Perfection : Type) (DesirableIn PerfectIn : Being → Perfection → Prop)
      (BetterFor : Being → Being → Prop) (real machine : Being) (p : Perfection),
    DesirableInsofarAsPerfectReading DesirableIn PerfectIn →
    RealPerfectionsExceed PerfectIn real machine p →
    RespectDominanceMakesBetter BetterFor DesirableIn →
    StayOutVerdict BetterFor real machine) ∧
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (DesirableIn : Being → Perfection → Prop) (BetterFor : Being → Being → Prop)
      (real machine : Being),
    ExperientialismReading experience DesirableIn →
    SameExperience experience real machine →
    SameProfileBetterRequiresRespectDifference experience BetterFor DesirableIn →
    ¬ StayOutVerdict BetterFor real machine) ∧
  (∀ (Being Perfection : Type) (DesirableIn PerfectIn : Being → Perfection → Prop),
    DesirableInsofarAsPerfectReading DesirableIn PerfectIn ↔
      PerfectMakesDesirableReading DesirableIn PerfectIn ∧
      DesirableOnlyIfPerfectReading DesirableIn PerfectIn) ∧
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (DesirableIn PerfectIn : Being → Perfection → Prop) (real machine : Being) (p : Perfection),
    ExperientialismReading experience DesirableIn →
    SameExperience experience real machine →
    RealPerfectionsExceed PerfectIn real machine p →
    (PerfectMakesDesirableReading DesirableIn PerfectIn →
        DesirableIn machine p ∧ ¬ PerfectIn machine p) ∧
    (DesirableOnlyIfPerfectReading DesirableIn PerfectIn →
        ¬ DesirableIn real p ∧ PerfectIn real p)) ∧
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (DesirableIn : Being → Perfection → Prop),
    (∃ (real machine : Being) (BetterFor : Being → Being → Prop),
        SameExperience experience real machine ∧ StayOutVerdict BetterFor real machine ∧
        SameProfileBetterRequiresRespectDifference experience BetterFor DesirableIn) ↔
      ExperientialismFails experience DesirableIn) ∧
  (∀ (Being Profile : Type) (experience : Being → Profile)
      (BetterFor : Being → Being → Prop) (real machine : Being),
    SameExperience experience real machine → StayOutVerdict BetterFor real machine →
      ¬ WelfareExperientialismReading experience BetterFor) ∧
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (DesirableIn PerfectIn : Being → Perfection → Prop) (BetterFor : Being → Being → Prop)
      (real machine : Being) (p : Perfection),
    DesirableInsofarAsPerfectReading DesirableIn PerfectIn →
    RealPerfectionsExceed PerfectIn real machine p →
    RespectDominanceMakesBetter BetterFor DesirableIn →
    SameExperience experience real machine →
    ¬ WelfareExperientialismReading experience BetterFor) ∧
  (∀ (Being Perfection Profile : Type) (experience : Being → Profile)
      (DesirableIn : Being → Perfection → Prop) (BetterFor : Being → Being → Prop),
    WelfareExperientialismReading experience BetterFor →
    SameProfileDifferenceMakesBetter experience BetterFor DesirableIn →
    ExperientialismReading experience DesirableIn) ∧
  (∀ (Being Perfection : Type) (DesirableIn PerfectIn : Being → Perfection → Prop)
      (real machine : Being) (p : Perfection),
    RealPerfectionsExceed PerfectIn real machine p →
    (PinnedStayOutVerdict DesirableIn real machine p ↔
      (PerfectIn real p → DesirableIn real p) ∧ (DesirableIn machine p → PerfectIn machine p))) ∧
  (∀ (Being Perfection : Type) (DesirableIn PerfectIn Has : Being → Perfection → Prop),
    (∀ x p, DesirableIn x p → Has x p) →
    PerfectInsofarAsInActReading PerfectIn Has →
    DesirableOnlyIfPerfectReading DesirableIn PerfectIn) ∧
  ((¬ ∀ (Being Perfection : Type) (GoodIn DesirableIn PerfectIn Has : Being → Perfection → Prop),
      GoodIsDesirableReading GoodIn DesirableIn →
      PerfectMakesDesirableReading DesirableIn PerfectIn →
      PerfectInsofarAsInActReading PerfectIn Has →
      GoodnessIsActualityReading GoodIn Has) ∧
    (¬ ∀ (Being Perfection : Type) (GoodIn DesirableIn PerfectIn Has : Being → Perfection → Prop),
      GoodIsDesirableReading GoodIn DesirableIn →
      DesirableOnlyIfPerfectReading DesirableIn PerfectIn →
      PerfectInsofarAsInActReading PerfectIn Has →
      GoodnessIsActualityReading GoodIn Has))

/-! ## A finite machine carrier

Three lives and four goods. `rich` is the profile of a life as of achieving,
having friends, knowing and enjoying; `dull` presents only knowing. The real life
actually has all four goods; the machine life has only the felt pleasure, counted
here as an act of its sensitive power, and lacks real achievement, friendship and
knowledge of what is; the drab life knows and has friends, but its profile presents
only the knowing. These are stipulations of the finite interpretation, not claims
about any actual life. -/
namespace Carrier

inductive Life | real | machine | drab deriving DecidableEq
inductive Good | achievement | friendship | knowledge | pleasure deriving DecidableEq
inductive Profile | rich | dull deriving DecidableEq

instance : Fintype Life := ⟨{.real, .machine, .drab}, by intro x; cases x <;> decide⟩
instance : Fintype Good :=
  ⟨{.achievement, .friendship, .knowledge, .pleasure}, by intro x; cases x <;> decide⟩
instance : Fintype Profile := ⟨{.rich, .dull}, by intro x; cases x <;> decide⟩

/-- Experiential profiles: the real and machine lives are indistinguishable from
the inside. -/
def experience : Life → Profile
  | .real => .rich
  | .machine => .rich
  | .drab => .dull

/-- Actual possession of a good (in act). -/
def has : Life → Good → Bool
  | .real, _ => true
  | .machine, .pleasure => true
  | .machine, _ => false
  | .drab, .knowledge => true
  | .drab, .friendship => true
  | .drab, _ => false

/-- The goods a profile presents as had. -/
def presents : Profile → Good → Bool
  | .rich, _ => true
  | .dull, .knowledge => true
  | .dull, _ => false

def Has (x : Life) (g : Good) : Prop := has x g = true

/-- Perfectionist desirability: desirable exactly in the goods actually had. -/
def perfectionist (x : Life) (g : Good) : Prop := has x g = true

/-- Hedonist desirability: desirable only in pleasure, and there exactly when the
profile presents pleasure. A function of the profile. -/
def hedonist (x : Life) (g : Good) : Prop := g = .pleasure ∧ presents (experience x) .pleasure = true

/-- A valuation of profiles under which every had good is desirable: the rich
profile values every good, the dull profile knowledge and friendship. A formal
interpretation, not a recorded position. -/
def profileValuation (x : Life) (g : Good) : Prop :=
  presents (experience x) g = true ∨ (experience x = .dull ∧ g = .friendship)

/-- Disjunctive partial experientialism: desirable in the goods actually had, and
in friendship whenever the profile presents friendship. -/
def partialExperiential (x : Life) (g : Good) : Prop :=
  has x g = true ∨ (g = .friendship ∧ presents (experience x) .friendship = true)

/-- Joint-necessity hybrid: desirable in a good exactly when it is both had and
presented in experience. -/
def jointHybrid (x : Life) (g : Good) : Prop :=
  has x g = true ∧ presents (experience x) g = true

/-- A desirability whose only respect of difference between the real and machine
lives is pleasure, which both have. A formal interpretation. -/
def offCase (x : Life) (g : Good) : Prop :=
  (x = .real ∧ g = .pleasure) ∨ (x = .drab ∧ g = .achievement)

/-- An arbitrary betterness that relates only the real life to the machine life. -/
def bare (x y : Life) : Prop := x = .real ∧ y = .machine

/-- The empty betterness relation. -/
def noBetter (_ _ : Life) : Prop := False

instance (x : Life) (g : Good) : Decidable (Has x g) := inferInstanceAs (Decidable (_ = _))
instance (x : Life) (g : Good) : Decidable (perfectionist x g) := inferInstanceAs (Decidable (_ = _))
instance (x : Life) (g : Good) : Decidable (hedonist x g) := inferInstanceAs (Decidable (_ ∧ _))
instance (x : Life) (g : Good) : Decidable (profileValuation x g) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (x : Life) (g : Good) : Decidable (partialExperiential x g) :=
  inferInstanceAs (Decidable (_ ∨ _))
instance (x : Life) (g : Good) : Decidable (jointHybrid x g) := inferInstanceAs (Decidable (_ ∧ _))
instance (x : Life) (g : Good) : Decidable (offCase x g) := inferInstanceAs (Decidable (_ ∨ _))
instance (x y : Life) : Decidable (bare x y) := inferInstanceAs (Decidable (_ ∧ _))
instance (x y : Life) : Decidable (noBetter x y) := inferInstanceAs (Decidable False)

end Carrier

open Carrier in
/-- Joint models and omission controls on the finite carrier, certified by result
"Experience-machine joint models and controls". `PerfectIn` is `Has` throughout,
and `DesirableIn` is a bare parameter (DESIRABLE_1). In rows 1–5 and 7 the
betterness relation is strict respect dominance of the model's desirability, so
both transfer statements hold there by construction and the verdict's failure in
rows 2 and 3 replays comparison conjunct 5.

1. Possession: q.5's biconditional, q.5's perfect-in-act reading (trivially), the
   case facts, both transfer statements and the stay-out verdict hold;
   experientialism fails.
2. Hedonist desirability: experientialism, the case facts and both transfer
   statements hold, the stay-out verdict fails; the backward half holds, the forward
   half and q.5's biconditional fail. The real life dominates the drab life, whose
   profile differs.
3. A profile valuation (formal interpretation): experientialism, the forward half
   and the case facts hold; the backward half, the biconditional and the stay-out
   verdict fail. It violates the as-having presupposition at the machine life.
4. Disjunctive partial experientialism: the forward half, the case facts and the
   stay-out verdict hold; the backward half and experientialism fail.
5. Joint-necessity hybrid: the backward half, the case facts and the stay-out
   verdict hold; the forward half (at the drab life's unpresented friendship) and
   experientialism fail.
6. Bridge omission: with the hedonist desirability and a betterness relating only
   the real to the machine life, experientialism, same experience and the verdict
   hold and the same-profile bridge fails.
7. Unpinned respect: same experience, the case facts, the stay-out verdict and the
   bridge hold while the real life is not desirable in achievement, the pinned
   verdict fails, and both halves fail.
8. Welfare experientialism with q.5: q.5's biconditional, the case facts, welfare
   experientialism (empty betterness) and the bridge hold; experientialism about
   desirability fails. -/
def ExperienceMachineControls : Prop :=
  -- 1. possession
  (DesirableInsofarAsPerfectReading perfectionist Has ∧
    PerfectInsofarAsInActReading Has Has ∧
    SameExperience experience .real .machine ∧
    RealPerfectionsExceed Has .real .machine .achievement ∧
    RespectDominanceMakesBetter (Dominates perfectionist) perfectionist ∧
    SameProfileBetterRequiresRespectDifference experience (Dominates perfectionist) perfectionist ∧
    StayOutVerdict (Dominates perfectionist) .real .machine ∧
    ¬ ExperientialismReading experience perfectionist) ∧
  -- 2. hedonist
  (ExperientialismReading experience hedonist ∧
    SameExperience experience .real .machine ∧
    RealPerfectionsExceed Has .real .machine .achievement ∧
    RespectDominanceMakesBetter (Dominates hedonist) hedonist ∧
    SameProfileBetterRequiresRespectDifference experience (Dominates hedonist) hedonist ∧
    ¬ StayOutVerdict (Dominates hedonist) .real .machine ∧
    DesirableOnlyIfPerfectReading hedonist Has ∧
    ¬ PerfectMakesDesirableReading hedonist Has ∧
    ¬ DesirableInsofarAsPerfectReading hedonist Has ∧
    Dominates hedonist .real .drab ∧ ¬ SameExperience experience .real .drab) ∧
  -- 3. profile valuation
  (ExperientialismReading experience profileValuation ∧
    PerfectMakesDesirableReading profileValuation Has ∧
    SameExperience experience .real .machine ∧
    RealPerfectionsExceed Has .real .machine .achievement ∧
    ¬ DesirableOnlyIfPerfectReading profileValuation Has ∧
    ¬ DesirableInsofarAsPerfectReading profileValuation Has ∧
    ¬ StayOutVerdict (Dominates profileValuation) .real .machine ∧
    (profileValuation .machine .achievement ∧ ¬ Has .machine .achievement)) ∧
  -- 4. disjunctive partial experientialism
  (PerfectMakesDesirableReading partialExperiential Has ∧
    RealPerfectionsExceed Has .real .machine .achievement ∧
    SameExperience experience .real .machine ∧
    StayOutVerdict (Dominates partialExperiential) .real .machine ∧
    ¬ DesirableOnlyIfPerfectReading partialExperiential Has ∧
    ¬ ExperientialismReading experience partialExperiential) ∧
  -- 5. joint-necessity hybrid
  (DesirableOnlyIfPerfectReading jointHybrid Has ∧
    RealPerfectionsExceed Has .real .machine .achievement ∧
    SameExperience experience .real .machine ∧
    StayOutVerdict (Dominates jointHybrid) .real .machine ∧
    ¬ PerfectMakesDesirableReading jointHybrid Has ∧
    ¬ ExperientialismReading experience jointHybrid) ∧
  -- 6. bridge omission
  (ExperientialismReading experience hedonist ∧
    SameExperience experience .real .machine ∧
    StayOutVerdict bare .real .machine ∧
    ¬ SameProfileBetterRequiresRespectDifference experience bare hedonist) ∧
  -- 7. unpinned respect
  (SameExperience experience .real .machine ∧
    RealPerfectionsExceed Has .real .machine .achievement ∧
    StayOutVerdict (Dominates offCase) .real .machine ∧
    SameProfileBetterRequiresRespectDifference experience (Dominates offCase) offCase ∧
    ¬ PinnedStayOutVerdict offCase .real .machine .achievement ∧
    ¬ PerfectMakesDesirableReading offCase Has ∧
    ¬ DesirableOnlyIfPerfectReading offCase Has) ∧
  -- 8. welfare experientialism with q.5
  (DesirableInsofarAsPerfectReading perfectionist Has ∧
    SameExperience experience .real .machine ∧
    RealPerfectionsExceed Has .real .machine .achievement ∧
    WelfareExperientialismReading experience noBetter ∧
    SameProfileBetterRequiresRespectDifference experience noBetter perfectionist ∧
    ¬ ExperientialismReading experience perfectionist)

end TruthCore.Ethics.ExperienceMachine
