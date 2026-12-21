module

public import TruthCore.Modal.ModalOntologicalCase

/-!
Issue #437, test 5: the reverse ontological argument and Collin's proposed
symmetry breaker (J. H. Collin, *The reverse ontological argument*, Analysis
82(3), 2022, pp. 410–416; passage 9b2ecaeb), stated on the case instance of
`G` of `ModalOntologicalCase` (some concrete GOD_4 exists at a world).

Collin argues that the reverse premise ROA1 (possibly no perfect being exists)
entails NED (the actual physical things are not essentially dependent on a
perfect being), and that entitlement to ROA1 therefore waits on entitlement to
NED, while entitlement to OA1 (possibly a perfect being exists) does not. This
module encodes only the modal skeleton that this asymmetry claim uses:

* `reverseExcludesDependence` (Collin's step, `ReverseExcludesDependence`):
  with the actual conditional, the population actually holding and the bridge
  "essential dependence of a population that holds at `w` puts a concrete GOD_4
  at `w`", possible absence of a concrete GOD_4 excludes essential dependence.
* `StrictRequirementMirror` (analyst formulation): the modal shadow of
  dependence, strict requirement `□(P → G)`, is decided in opposite directions
  by the two possibility premises: possible existence (with Euclidean access and
  the boxed conditional) gives it for every population `P`, and possible
  absence (with the actual conditional, reflexivity and `P` holding at `w`)
  gives its negation. The forward half is the Euclidean transport step of
  `ModalOntologicalCase.necessaryConcreteOfModal` (local `EuclideanAt`); the
  reverse half is the instance of `ReverseExcludesDependence` whose dependence
  reading is strict requirement itself, with the bridge supplied by reflexivity.
* `Controls`: an omission model for each premise of both schemas, and one
  profile under two dependence readings in which the possibility bundle holds
  while essential dependence holds under one reading and fails under the other.
  That pair is agnostic by construction: possible existence with reflexivity puts
  `G` at `w`, so the bridge holds vacuously and the primitive is unconstrained.
  It shows that the encoding leaves the primitive open under that bundle, not
  that Collin's relation is open.

Essential dependence is a declared primitive (`DependenceReading`); no
grounding, causal or hyperintensional analysis is given, and the only constraint
on it is the explicit bridge `DependenceGivesActualGodAt`. Read as modal
existential dependence instead, its negation would be the negation of
`PopulationRequiresGodAt`, which the forward half settles; the disambiguation
record of Collin's `NED` keeps the two readings apart. The epistemic part
of Collin's argument (coherence, a posteriori warrant, undercutting defeat) is
not encoded here; it stays in the claim and statement records with this
module's theorems as its formal evidence. Neither possibility premise is
asserted, and nothing here is evidence that either holds.
-/

@[expose] public section

namespace TruthCore.Modal.ReverseOntologicalSymmetry

open TruthCore.Case.Catholicism (Signature)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.ActualEuclidean (EuclideanAt)
open TruthCore.Causality.NecessarilyUnderived (ActualReflexive)
open TruthCore.Isabelle.AFP.GoedelGod (MProp)
open TruthCore.Modal.FrameBox (FrameNecessaryAt)
open TruthCore.Modal.NecessaryIfExistent (ActualConditional PossibleNonexistence)
open TruthCore.Modal.ModalOntologicalCase

variable {W : Type}

/-- ROA1 for the case instance: some world accessible from `w` has no concrete
GOD_4. The generic `PossibleNonexistence` of `NecessaryIfExistent` applied to
`GodConcreteExists`. Possibility is accessibility, not conceivability. -/
def GodPossiblyAbsentAt (σ : Signature) (m : Profile W σ.Being) (w : W) : Prop :=
  PossibleNonexistence m.ontic.frame (GodConcreteExists σ m) w

/-- The actual conditional for the case instance: if some concrete GOD_4 exists
at `w`, some concrete GOD_4 exists at every world accessible from `w`. Weaker
than the boxed conditional `GodNecessaryIfExistentAt` together with reflexivity
at `w` (`actualConditional_of_boxed`). -/
def GodActualConditionalAt (σ : Signature) (m : Profile W σ.Being) (w : W) : Prop :=
  ActualConditional m.ontic.frame (GodConcreteExists σ m) w

/-- Strict requirement: every world accessible from `w` at which the population
proposition `P` holds has a concrete GOD_4 (`□(P → G)` in the frame box). The
modal shadow of essential dependence; not dependence, grounding or causation. -/
def PopulationRequiresGodAt (σ : Signature) (m : Profile W σ.Being)
    (P : MProp W) (w : W) : Prop :=
  FrameNecessaryAt m.ontic.frame (fun v => P v → GodConcreteExists σ m v) w

/-- A reading of essential dependence on a concrete GOD_4: a primitive relation
between a population proposition and a world. Nothing defines it; it is
constrained only by the explicit bridge `DependenceGivesActualGodAt`. -/
structure DependenceReading (W : Type) where
  dependsOnGodAt : MProp W → W → Prop

/-- The population `P` essentially depends on a concrete GOD_4 at `w`, under
the supplied primitive reading. -/
def EssentiallyDependsAt (d : DependenceReading W) (P : MProp W) (w : W) : Prop :=
  d.dependsOnGodAt P w

/-- Collin's NED for the selected population: `P` does not essentially depend
on a concrete GOD_4 at `w`. -/
def NotEssentiallyDependentAt (d : DependenceReading W) (P : MProp W) (w : W) : Prop :=
  ¬ d.dependsOnGodAt P w

/-- The bridge used by Collin's step: if `P` essentially depends on a concrete
GOD_4 at `w` and `P` holds at `w`, some concrete GOD_4 exists at `w`. A local
consequence only; it does not say dependence entails strict requirement. -/
def DependenceGivesActualGodAt (d : DependenceReading W) (σ : Signature)
    (m : Profile W σ.Being) (P : MProp W) (w : W) : Prop :=
  d.dependsOnGodAt P w → P w → GodConcreteExists σ m w

/-- The boxed conditional with reflexivity at `w` gives the actual conditional. -/
theorem actualConditional_of_boxed (σ : Signature) (m : Profile W σ.Being) (w : W)
    (hReflexive : ActualReflexive m.ontic w) (hIf : GodNecessaryIfExistentAt σ m w) :
    GodActualConditionalAt σ m w :=
  hIf w hReflexive

/-- Collin's step, schematically: given the actual conditional, `P` holding at
`w` and the dependence bridge, possible absence of a concrete GOD_4 excludes
essential dependence of `P`. Reflexivity, Euclidean access and the boxed
conditional are not used. -/
def ReverseExcludesDependence : Prop :=
  ∀ {W : Type} (σ : Signature) (m : Profile W σ.Being) (d : DependenceReading W)
    (P : MProp W) (w : W),
    GodActualConditionalAt σ m w → P w → DependenceGivesActualGodAt d σ m P w →
      GodPossiblyAbsentAt σ m w → NotEssentiallyDependentAt d P w

/-- The two possibility premises decide strict requirement in opposite
directions. Possible existence, Euclidean access at `w` and the boxed
conditional give strict requirement for every population `P`, whether or not `P`
holds anywhere; possible absence, the actual conditional, reflexivity at `w` and
`P` holding at `w` give its negation. Each conjunct carries its own premises;
neither possibility premise is asserted. -/
def StrictRequirementMirror : Prop :=
  ∀ {W : Type} (σ : Signature) (m : Profile W σ.Being) (P : MProp W) (w : W),
    (EuclideanAt m.ontic.frame w → GodNecessaryIfExistentAt σ m w →
      GodPossiblyExistsAt σ m w → PopulationRequiresGodAt σ m P w) ∧
    (GodActualConditionalAt σ m w → ActualReflexive m.ontic w → P w →
      GodPossiblyAbsentAt σ m w → ¬ PopulationRequiresGodAt σ m P w)

/-! ## Finite controls -/

/-- A two-world profile over `boolSignature` with a supplied frame and
existence assignment; every candidate is concrete (category-constant, as in
`ModalOntologicalCase.boolProfile`). -/
def frameProfile (access : Bool → Bool → Prop) (ex : Bool → Bool → Prop) :
    Profile Bool boolSignature.Being where
  ontic := { frame := ⟨access⟩, ExistsAt := ex, Causes := fun _ _ _ => False }
  concrete := fun _ => True  -- category-constant: intended (the models test the modal structure, not the concrete/abstract line)
  grounds := fun _ _ _ => False

/-- World `false` accesses itself and `true`; `true` accesses only itself. Not
Euclidean at `false`. Candidate `false` exists only at world `true`. -/
def ascendingLate : Profile Bool boolSignature.Being :=
  frameProfile (fun x y => x = false ∨ y = true) (fun v x => v = true ∧ x = false)

/-- Every world accesses only `true`, so `false` is not reflexive. Nothing exists. -/
def toTrueNobody : Profile Bool boolSignature.Being :=
  frameProfile (fun _ y => y = true) (fun _ _ => False)

/-- Dependence everywhere, and dependence nowhere. -/
def dependsAlways : DependenceReading Bool := ⟨fun _ _ => True⟩
def dependsNever : DependenceReading Bool := ⟨fun _ _ => False⟩

/-- Population true everywhere, and only at world `false`. -/
def everywhere : MProp Bool := fun _ => True
def onlyFalse : MProp Bool := fun v => v = false

/-- Omission, nonvacuity and agnosticism controls at standpoint `false`.
(1) `nobody`: every premise of Collin's step and of the reverse half of the
mirror holds, with both conclusions.
(2) `onlyHere`: every premise of Collin's step but the actual conditional
holds, and dependence holds.
(3) `nobody`: every premise of Collin's step but the dependence bridge holds,
and dependence holds.
(4) `nobody`: every premise of Collin's step but `P` holding at `w` holds, and
dependence holds.
(5) `onlyHere`, population `onlyFalse`: every premise of the reverse half but
the actual conditional holds, and strict requirement holds.
(6) `toTrueNobody`: every premise of the reverse half but reflexivity holds,
and strict requirement holds.
(7) `onlyHere`: every premise of the forward half but the boxed conditional
holds, and strict requirement fails.
(8) `nobody`: every premise of the forward half but possible existence holds,
and strict requirement fails.
(9) `ascendingLate`: every premise of the forward half but Euclidean access
holds, and strict requirement fails.
(10) `fixedOne`: possible existence, the boxed conditional, Euclidean access,
reflexivity and `P` all hold, with strict requirement, and the dependence bridge
holds under both readings: dependence holds under `dependsAlways` and fails
under `dependsNever`. One profile under two readings; the bridge holds
vacuously because `G` holds at `w`.
(11) `nobody`, empty population: every premise of the reverse half but `P`
holding at `w` holds, and strict requirement holds.
(12) `fixedOne`: every premise of the reverse half and of Collin's step but
possible absence holds, and strict requirement and dependence both hold. -/
def Controls : Prop :=
  (GodActualConditionalAt boolSignature nobody false ∧ ActualReflexive nobody.ontic false ∧
    everywhere false ∧ DependenceGivesActualGodAt dependsNever boolSignature nobody everywhere false ∧
    GodPossiblyAbsentAt boolSignature nobody false ∧
    NotEssentiallyDependentAt dependsNever everywhere false ∧
    ¬ PopulationRequiresGodAt boolSignature nobody everywhere false) ∧
  (¬ GodActualConditionalAt boolSignature onlyHere false ∧ everywhere false ∧
    DependenceGivesActualGodAt dependsAlways boolSignature onlyHere everywhere false ∧
    GodPossiblyAbsentAt boolSignature onlyHere false ∧
    EssentiallyDependsAt dependsAlways everywhere false) ∧
  (GodActualConditionalAt boolSignature nobody false ∧ everywhere false ∧
    ¬ DependenceGivesActualGodAt dependsAlways boolSignature nobody everywhere false ∧
    GodPossiblyAbsentAt boolSignature nobody false ∧
    EssentiallyDependsAt dependsAlways everywhere false) ∧
  (GodActualConditionalAt boolSignature nobody false ∧ ¬ (fun _ => False : MProp Bool) false ∧
    DependenceGivesActualGodAt dependsAlways boolSignature nobody (fun _ => False) false ∧
    GodPossiblyAbsentAt boolSignature nobody false ∧
    EssentiallyDependsAt dependsAlways (fun _ => False) false) ∧
  (¬ GodActualConditionalAt boolSignature onlyHere false ∧ ActualReflexive onlyHere.ontic false ∧
    onlyFalse false ∧ GodPossiblyAbsentAt boolSignature onlyHere false ∧
    PopulationRequiresGodAt boolSignature onlyHere onlyFalse false) ∧
  (GodActualConditionalAt boolSignature toTrueNobody false ∧
    ¬ ActualReflexive toTrueNobody.ontic false ∧ onlyFalse false ∧
    GodPossiblyAbsentAt boolSignature toTrueNobody false ∧
    PopulationRequiresGodAt boolSignature toTrueNobody onlyFalse false) ∧
  (EuclideanAt onlyHere.ontic.frame false ∧ ¬ GodNecessaryIfExistentAt boolSignature onlyHere false ∧
    GodPossiblyExistsAt boolSignature onlyHere false ∧
    ¬ PopulationRequiresGodAt boolSignature onlyHere everywhere false) ∧
  (EuclideanAt nobody.ontic.frame false ∧ GodNecessaryIfExistentAt boolSignature nobody false ∧
    ¬ GodPossiblyExistsAt boolSignature nobody false ∧
    ¬ PopulationRequiresGodAt boolSignature nobody everywhere false) ∧
  (¬ EuclideanAt ascendingLate.ontic.frame false ∧
    GodNecessaryIfExistentAt boolSignature ascendingLate false ∧
    GodPossiblyExistsAt boolSignature ascendingLate false ∧
    ¬ PopulationRequiresGodAt boolSignature ascendingLate everywhere false) ∧
  (EuclideanAt fixedOne.ontic.frame false ∧ ActualReflexive fixedOne.ontic false ∧
    GodNecessaryIfExistentAt boolSignature fixedOne false ∧
    GodPossiblyExistsAt boolSignature fixedOne false ∧ everywhere false ∧
    PopulationRequiresGodAt boolSignature fixedOne everywhere false ∧
    DependenceGivesActualGodAt dependsAlways boolSignature fixedOne everywhere false ∧
    DependenceGivesActualGodAt dependsNever boolSignature fixedOne everywhere false ∧
    EssentiallyDependsAt dependsAlways everywhere false ∧
    NotEssentiallyDependentAt dependsNever everywhere false) ∧
  (GodActualConditionalAt boolSignature nobody false ∧ ActualReflexive nobody.ontic false ∧
    ¬ (fun _ => False : MProp Bool) false ∧ GodPossiblyAbsentAt boolSignature nobody false ∧
    PopulationRequiresGodAt boolSignature nobody (fun _ => False) false) ∧
  (GodActualConditionalAt boolSignature fixedOne false ∧ ActualReflexive fixedOne.ontic false ∧
    everywhere false ∧ ¬ GodPossiblyAbsentAt boolSignature fixedOne false ∧
    DependenceGivesActualGodAt dependsAlways boolSignature fixedOne everywhere false ∧
    PopulationRequiresGodAt boolSignature fixedOne everywhere false ∧
    EssentiallyDependsAt dependsAlways everywhere false)

end TruthCore.Modal.ReverseOntologicalSymmetry
