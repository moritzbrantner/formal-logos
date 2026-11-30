module

public import TruthCore.Alternatives.ChineseRoom
public import TruthCore.Causality.SelectedAncestry

/-!
# An origin boundary for actual apprehension

Analyst reconstruction, attribution deferred. The Chinese-room frame already
distinguishes a bearer's actual grasp of content (`UNDERSTANDING_1`) from
symbol behaviour and another subject's interpretation of its symbols. This
module reuses that primitive, not a definition of cognition by performance.

The existing `Profile`, `ActualConcreteGround`, `Cone` and `ActualRoot` own
grounding and actuality. No new causal relation is introduced; grounding is
not identified with efficient total giving of esse or with temporal origin.
The shared `CausalityFrame` has no grounding field, so this investigation uses
the established grounding family's `Profile` rather than adding an unused
frame or copying its primitives.

The result supplies the unexcluded branch of the existing thinker-root
investigation: under accessibility of apprehending ground predecessors (a
consequence of, and strictly weaker than, the selected cone's
well-foundedness), actual cognition has an ancestor with no apprehending
predecessor. That same bearer is either
a selected-ground root or is grounded by nonapprehenders. The latter is a
realization obligation, not a definition of strong emergence or a proof of
inexplicability. Identity/reduction, whole-system realization, source-owned
manifestation and an irreducible law remain different explanatory proposals.

The statement concerns the chosen actual world. The inherited understanding
predicate is world-free; applying it at `w` is a semantic interpretation
obligation and does not assert cognition in every possible world. No
well-foundedness, actuality, apprehension or intellectual-perfection bridge
is proved about the real world by this conditional construction.
-/

@[expose] public section

namespace TruthCore.Causality.ApprehensionOrigin

open TruthCore.Alternatives.ChineseRoom (Frame UnderstandsIntrinsically)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.CogitoNecessaryConcrete (ActualConcreteGround)
open TruthCore.Causality.NecessaryRootFork (ActualConcrete ActualRoot)
open TruthCore.Causality.SelectedAncestry (Cone)

variable {W B α C K E : Type}

/-- A bearer itself actually grasps at least one content, in the existing
`UNDERSTANDING_1` sense. This is neither `HAS_INTELLECT_1` as a capacity nor a
reductive analysis of understanding. The content may differ between bearers;
preserving intellectual perfection does not transfer every intentional object.
Nothing here says that the bearer is causally or constitutively underived. -/
def Apprehender (F : Frame B α C K E) (x : B) : Prop :=
  ∃ content, UnderstandsIntrinsically F x content

/-- OPEN application premise: the selected individual is actual and concrete
at `w` and itself actually grasps some content. First-person access can warrant
a token understanding claim without establishing this concreteness bridge,
the completeness of `m.grounds`, or the ancestry assumption. -/
def SelectedActualApprehender (m : Profile W B) (w : W)
    (F : Frame B α C K E) (selected : B) : Prop :=
  ActualConcrete m w selected ∧ Apprehender F selected

/-- No bearer that itself grasps any content precedes `x` along a nonempty
finite path of the SAME actual-concrete-ground relation at `w`. This permits
nonapprehending grounds, does not deny a causal explanation, and is not the
assertion that a noncognitive physical base fails to necessitate cognition.
It also excludes a positive self-loop, should one be proposed; either
foundation premise of the origin results (selected-cone well-foundedness or the
weaker apprehending-predecessor accessibility) precludes such a loop at the
derived witness. -/
def NoApprehendingPredecessor (m : Profile W B) (w : W)
    (F : Frame B α C K E) (x : B) : Prop :=
  ∀ y, Relation.TransGen (ActualConcreteGround m w) y x → ¬ Apprehender F y

/-- `y` itself grasps some content and precedes `x` along a nonempty finite
path of the SAME actual-concrete-ground relation at `w`. Unlike
`ThinkingRootFork.ThinkerPredecessor`, distinctness is not required: an
apprehending bearer on a positive ground cycle through itself is its own
apprehending predecessor. Nonapprehending intermediate grounds are allowed. -/
def ApprehendingPredecessor (m : Profile W B) (w : W)
    (F : Frame B α C K E) (y x : B) : Prop :=
  Apprehender F y ∧ Relation.TransGen (ActualConcreteGround m w) y x

/-- OPEN foundation premise, weaker sibling of `ConeWellFounded`: the selected
bearer is accessible under `ApprehendingPredecessor`, so there is no infinite
descending chain, and hence no cycle, of apprehending actual-ground
predecessors below it. Nonapprehending actual grounds are left unconstrained:
they may regress without end or cycle among themselves. This premise concerns
apprehenders only; it is not the well-foundedness of complete physical or
metaphysical grounding below the bearer. -/
def ApprehendingPredecessorAccessible (m : Profile W B) (w : W)
    (F : Frame B α C K E) (selected : B) : Prop :=
  Acc (ApprehendingPredecessor m w F) selected

/-- Some actual concrete ancestor `x` itself understands the witnessed content
and has no apprehending nonempty-path predecessor. The SAME `x` is either an
actual root of the selected grounding relation, or has an actual concrete
ground. In the second case every actual concrete ground lacks apprehension
of every content, by `NoApprehendingPredecessor` and a one-edge path.

The final content need not be the starting bearer's content. Roothood adds no
necessity, uniqueness, self-knowledge, divine identity, immateriality or pure
perfection. The grounded alternative adds no irreducibility, emergence law,
efficient totality, or absence of an explanation. The alternatives classify
this witness only; distinct parts of the same world may realize both kinds. -/
def ApprehensionOriginFork (m : Profile W B) (w : W)
    (F : Frame B α C K E) (selected : B) : Prop :=
  ∃ x content, Cone m w selected x ∧ UnderstandsIntrinsically F x content ∧
    NoApprehendingPredecessor m w F x ∧
    (ActualRoot m w x ∨ ∃ y, ActualConcreteGround m w y x)

/-! ## Strictness control for the accessibility weakening

One world and two concrete existing Booleans. `false` grounds every bearer,
itself included; only `true` understands, and it has one content. The selected
bearer `true` is an actual apprehender whose only ground is the nonapprehending
`false`, so no apprehending predecessor lies below it. The selected cone still
contains `false` with a ground self-loop, so the cone is not well-founded. This
finite interpretation separates the two premises only; it is not a model of
physical grounding, cognition or a real regress. -/

namespace Control

/-- The ground profile: `false` grounds every bearer at the single world. -/
def profile : Profile Unit Bool where
  ontic := ⟨⟨fun _ _ => True⟩, fun _ _ => True, fun _ _ _ => False⟩
  concrete := fun _ => True  -- category-constant: intended (every bearer is concrete so that only grounding and understanding separate the two premises)
  grounds := fun _ y _ => y = false

/-- The understanding frame: only `true` grasps the one content. -/
def frame : Frame Bool Unit Unit Unit Unit where
  org := fun _ => ⟨Unit, ⟨fun _ _ => (), (), ∅⟩⟩
  power := fun _ => ()
  func := fun _ => ()
  realizedIn := fun _ _ => False
  Understands := fun x _ => x = true

/-- The selected `true` is an actual apprehender, apprehending-predecessor
accessibility holds at it, and its complete actual cone is not well-founded. -/
def Strictness : Prop :=
  SelectedActualApprehender profile () frame true ∧
    ApprehendingPredecessorAccessible profile () frame true ∧
    ¬ TruthCore.Causality.SelectedAncestry.ConeWellFounded profile () true

end Control

end TruthCore.Causality.ApprehensionOrigin
