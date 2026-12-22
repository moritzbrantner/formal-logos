module

public import Mathlib.Logic.Equiv.Defs
public import TruthCore.Modal.Kripke
public import TruthCore.Modal.DesignatedValidity
public import TruthCore.Mereology.Fission1397

/-!
# Pointed and unpointed frames: designated actuality (#467)

Analyst formulation for #467, attribution deferred. A *pointed* model is a Kripke
frame and valuation (the *unpointed* data, reused from `TruthCore.Modal.Kripke`)
together with one designated world, read as the actual one. The designation is
semantic input: nothing here selects, causes or explains it, and accessibility is
not causal selection or travel between worlds. Worlds are analyst indices; a model
shows a bundle satisfiable, not metaphysically possible.

The module asks how much of the designation the unpointed data fix.

* A valuation-preserving frame automorphism preserves the truth of every formula of
  the propositional modal language (`holds_iff`). So no formula defines a world that
  an automorphism moves (`not_definable`), and no selection rule from the unpointed
  data that commutes with relabelling picks one of two swapped worlds
  (`no_equivariant_choice`, through #1397's `Fission1397.no_choice`).
* A contrastive relation `E a b` ("a rather than b") invariant under such an
  automorphism cannot favour a over its image without favouring the image over a
  (`invariant_not_contrastive`).
* The fork `Fork` for a designated world (no rival, every rival contrastively
  favoured against, some rival not) is covered by classical logic alone
  (`fork_coverage`); that coverage is definitional and no discovery. The
  discriminating bridge is `symmetric_rival_brute`: an automorphism-invariant
  standard on a world with an accessible swapped twin falls in the brute branch.

Contrastive favouring here is a formal discriminator, not explanatory adequacy
(cf. #736: an actuality marker passes formal discrimination). See
`docs/notes/pointed-actuality-467.md`.
-/

@[expose] public section

namespace TruthCore.Modal.PointedActuality

open TruthCore.Modal

variable {W Atom : Type}

/-! ## Automorphisms and invariance -/

/-- A valuation-preserving frame automorphism: a permutation of worlds that
preserves and reflects accessibility and every atom's truth. -/
structure Automorphism (frame : Frame W) (val : Valuation W Atom) where
  map : W ≃ W
  access_iff : ∀ v w, frame.access (map v) (map w) ↔ frame.access v w
  val_iff : ∀ w p, val (map w) p ↔ val w p

/-- Every formula has the same truth value at a world and at its image. -/
theorem holds_iff {frame : Frame W} {val : Valuation W Atom}
    (σ : Automorphism frame val) :
    ∀ (φ : Formula Atom) (w : W), Holds frame val (σ.map w) φ ↔ Holds frame val w φ
  | .atom p, w => σ.val_iff w p
  | .falsum, _ => Iff.rfl
  | .imp φ ψ, w => imp_congr (holds_iff σ φ w) (holds_iff σ ψ w)
  | .box φ, w => by
      show (∀ v, frame.access (σ.map w) v → Holds frame val v φ) ↔
        (∀ v, frame.access w v → Holds frame val v φ)
      constructor
      · intro h v hv
        exact (holds_iff σ φ v).1 (h (σ.map v) ((σ.access_iff w v).2 hv))
      · intro h v hv
        have hv' : frame.access w (σ.map.symm v) := by
          rw [← σ.access_iff, Equiv.apply_symm_apply]; exact hv
        have := (holds_iff σ φ (σ.map.symm v)).2 (h _ hv')
        rwa [Equiv.apply_symm_apply] at this
  | .diamond φ, w => by
      show (∃ v, frame.access (σ.map w) v ∧ Holds frame val v φ) ↔
        (∃ v, frame.access w v ∧ Holds frame val v φ)
      constructor
      · rintro ⟨v, hv, hφ⟩
        refine ⟨σ.map.symm v, ?_, ?_⟩
        · rw [← σ.access_iff, Equiv.apply_symm_apply]; exact hv
        · rw [← holds_iff σ φ, Equiv.apply_symm_apply]; exact hφ
      · rintro ⟨v, hv, hφ⟩
        exact ⟨σ.map v, (σ.access_iff w v).2 hv, (holds_iff σ φ v).2 hφ⟩

/-- The formula `φ` is true at exactly the world `a` of the unpointed model. -/
def Defines (frame : Frame W) (val : Valuation W Atom) (φ : Formula Atom) (a : W) :
    Prop :=
  ∀ w, Holds frame val w φ ↔ w = a

/-- No formula defines a world that a valuation-preserving automorphism moves. -/
theorem not_definable {frame : Frame W} {val : Valuation W Atom}
    (σ : Automorphism frame val) (a : W) (moved : σ.map a ≠ a) :
    ¬ ∃ φ : Formula Atom, Defines frame val φ a := by
  rintro ⟨φ, hφ⟩
  exact moved ((hφ (σ.map a)).1 ((holds_iff σ φ a).2 ((hφ a).2 rfl)))

/-! ## Pointed models -/

/-- A pointed model: unpointed data plus a designated actual world. -/
structure Pointed (W Atom : Type) where
  frame : Frame W
  val : Valuation W Atom
  actual : W

/-- Two pointed models share their unpointed data (frame and valuation). -/
def SameUnpointed (P Q : Pointed W Atom) : Prop :=
  P.frame = Q.frame ∧ P.val = Q.val

/-- Truth at the designated world. -/
def ActuallyTrue (P : Pointed W Atom) (φ : Formula Atom) : Prop :=
  Holds P.frame P.val P.actual φ

/-- Possibility from the designated world: true at some world it accesses. -/
def PossibleFromActual (P : Pointed W Atom) (φ : Formula Atom) : Prop :=
  Holds P.frame P.val P.actual (.diamond φ)

/-- Global truth: true at every world, whichever is designated. -/
def GloballyTrue (P : Pointed W Atom) (φ : Formula Atom) : Prop :=
  ∀ w, Holds P.frame P.val w φ

/-- Relabel the unpointed data along a permutation of worlds. -/
def transport (e : W ≃ W) (d : Frame W × Valuation W Atom) :
    Frame W × Valuation W Atom :=
  (⟨fun v w => d.1.access (e.symm v) (e.symm w)⟩, fun w p => d.2 (e.symm w) p)

/-- An automorphism's permutation leaves the unpointed data unchanged. -/
theorem transport_fixed {frame : Frame W} {val : Valuation W Atom}
    (σ : Automorphism frame val) : transport σ.map (frame, val) = (frame, val) := by
  have ha : ∀ v w, frame.access (σ.map.symm v) (σ.map.symm w) ↔ frame.access v w := by
    intro v w
    rw [← σ.access_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hv : ∀ w p, val (σ.map.symm w) p ↔ val w p := by
    intro w p
    rw [← σ.val_iff, Equiv.apply_symm_apply]
  simp only [transport, Prod.mk.injEq]
  constructor
  · cases frame with
    | mk acc =>
      congr 1
      funext v w
      exact propext (ha v w)
  · funext w p
    exact propext (hv w p)

/-- No selection rule from unpointed data that commutes with relabelling worlds
picks one of two worlds that an automorphism swaps. Reuses #1397's `no_choice`. -/
theorem no_equivariant_choice {frame : Frame W} {val : Valuation W Atom}
    (σ : Automorphism frame val) (choose : Frame W × Valuation W Atom → W)
    (equiv : TruthCore.Mereology.Fission1397.Equivariant (transport σ.map) σ.map choose)
    (a b : W) (admissible : choose (frame, val) = a ∨ choose (frame, val) = b)
    (sa : σ.map a = b) (sb : σ.map b = a) (distinct : a ≠ b) : False :=
  TruthCore.Mereology.Fission1397.no_choice (transport σ.map) σ.map choose (frame, val) a b
    (transport_fixed σ) equiv admissible sa sb distinct

/-! ## Contrastive standards and the fork -/

/-- `E` is invariant under the permutation `e`. -/
def Invariant (e : W ≃ W) (E : W → W → Prop) : Prop :=
  ∀ a b, E (e a) (e b) ↔ E a b

/-- `E` favours `a` rather than `b`, and not `b` rather than `a`. -/
def Contrastive (E : W → W → Prop) (a b : W) : Prop :=
  E a b ∧ ¬ E b a

/-- An invariant relation does not contrastively favour a world over the world
an involutive swap exchanges it with. -/
theorem invariant_not_contrastive (e : W ≃ W) (E : W → W → Prop)
    (inv : Invariant e E) (a b : W) (sa : e a = b) (sb : e b = a) :
    ¬ Contrastive E a b := by
  rintro ⟨hab, hba⟩
  apply hba
  have := (inv a b).2 hab
  rwa [sa, sb] at this

/-- No-rival branch: every world accessible from `a` is `a` (#1049's
`IdentitySuccessors` at the single designation `a`). It also holds at a world
with no successors, and it is relative to the supplied access only: it is not
a claim that rivals are metaphysically impossible. -/
def NoRival (frame : Frame W) (a : W) : Prop :=
  DesignatedValidity.IdentitySuccessors frame (· = a)

/-- Selection branch: there is an accessible world other than `a`, and every such
rival is contrastively disfavoured by `E` against `a`. -/
def Selected (E : W → W → Prop) (frame : Frame W) (a : W) : Prop :=
  ¬ NoRival frame a ∧ ∀ v, frame.access a v → v ≠ a → Contrastive E a v

/-- Brute branch relative to `E`: some accessible rival is not contrastively
disfavoured against `a`. Brute relative to this standard only. -/
def Brute (E : W → W → Prop) (frame : Frame W) (a : W) : Prop :=
  ∃ v, frame.access a v ∧ v ≠ a ∧ ¬ Contrastive E a v

/-- The three branches for a designated world under a standard. -/
def Fork (E : W → W → Prop) (frame : Frame W) (a : W) : Prop :=
  NoRival frame a ∨ Selected E frame a ∨ Brute E frame a

/-- Coverage, by classical logic alone (a definitional trichotomy). -/
theorem fork_coverage (E : W → W → Prop) (frame : Frame W) (a : W) : Fork E frame a := by
  by_cases hb : Brute E frame a
  · exact Or.inr (Or.inr hb)
  by_cases hn : NoRival frame a
  · exact Or.inl hn
  refine Or.inr (Or.inl ⟨hn, fun v hv hne => ?_⟩)
  by_contra hc
  exact hb ⟨v, hv, hne, hc⟩

/-- The branches exclude each other pairwise. -/
theorem fork_exclusive (E : W → W → Prop) (frame : Frame W) (a : W) :
    ¬ (NoRival frame a ∧ Selected E frame a) ∧ ¬ (NoRival frame a ∧ Brute E frame a) ∧
      ¬ (Selected E frame a ∧ Brute E frame a) := by
  refine ⟨fun h => h.2.1 h.1, ?_, ?_⟩
  · rintro ⟨hn, v, hv, hne, _⟩
    exact hne (hn a rfl v hv)
  · rintro ⟨⟨_, hs⟩, v, hv, hne, hc⟩
    exact hc (hs v hv hne)

/-- The discriminating bridge: a standard invariant under an automorphism that
swaps the designated world with an accessible twin puts it in the brute branch. -/
theorem symmetric_rival_brute {frame : Frame W} {val : Valuation W Atom}
    (σ : Automorphism frame val) (E : W → W → Prop) (inv : Invariant σ.map E) (a : W)
    (moved : σ.map a ≠ a) (back : σ.map (σ.map a) = a) (acc : frame.access a (σ.map a)) :
    Brute E frame a :=
  ⟨σ.map a, acc, moved, invariant_not_contrastive σ.map E inv a (σ.map a) rfl back⟩

/-! ## Observer question and selection demand -/

/-- Indexical observation: from each world one observes that world's own history. -/
def Indexical (obs : W → W) : Prop := ∀ w, obs w = w

/-- The epistemic question "why do I observe this history?" answered at the
designation `a` by the indexical: one observes `a` because one is at `a`. -/
def ObserverAnswered (obs : W → W) (a : W) : Prop := obs a = a

/-- The metaphysical demand: a selection fact holds of `a` and of no other world. -/
def SelectionMet (sel : W → Prop) (a : W) : Prop := sel a ∧ ∀ v, sel v → v = a

/-! ## Finite controls -/

/-- Universal access on Bool worlds. -/
def univ : Frame Bool := ⟨fun _ _ => True⟩

/-- Twin worlds: one atom, true at both. -/
def twinVal : Valuation Bool Unit := fun _ _ => True

/-- Asymmetric worlds: the atom is true at `true` only. -/
def asymVal : Valuation Bool Unit := fun w _ => w = true

/-- The swap of Bool worlds. -/
def swap : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- The swap is a valuation-preserving automorphism of the twin model. -/
def twinSwap : Automorphism univ twinVal :=
  ⟨swap, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- Pointed twin and asymmetric models. -/
def twin (a : Bool) : Pointed Bool Unit := ⟨univ, twinVal, a⟩
def asym (a : Bool) : Pointed Bool Unit := ⟨univ, asymVal, a⟩

/-- The atom. -/
def p : Formula Unit := .atom ()

/-- A designation pointer: `true` rather than anything else. Not invariant. -/
def pointer : Bool → Bool → Prop := fun x y => x = true ∧ y = false

/-- A standard read off a valuation: the atom is true here and false there. -/
def byAtom (val : Valuation Bool Unit) : Bool → Bool → Prop :=
  fun x y => val x () ∧ ¬ val y ()

/-- One world accessing only itself. -/
def solo : Frame Unit := ⟨fun _ _ => True⟩

/-- The certificate for #467's controls 1–4 and the fork. -/
def Certificate : Prop :=
  -- general
  (∀ (W Atom : Type) (frame : Frame W) (val : Valuation W Atom)
      (σ : Automorphism frame val) (a : W), σ.map a ≠ a →
      ¬ ∃ φ : Formula Atom, Defines frame val φ a) ∧
  (∀ (W : Type) (e : W ≃ W) (E : W → W → Prop) (a b : W),
      Invariant e E → e a = b → e b = a → ¬ Contrastive E a b) ∧
  (∀ (W : Type) (E : W → W → Prop) (frame : Frame W) (a : W), Fork E frame a) ∧
  (∀ (W : Type) (E : W → W → Prop) (frame : Frame W) (a : W),
      ¬ (NoRival frame a ∧ Selected E frame a) ∧ ¬ (NoRival frame a ∧ Brute E frame a) ∧
        ¬ (Selected E frame a ∧ Brute E frame a)) ∧
  (∀ (W Atom : Type) (frame : Frame W) (val : Valuation W Atom)
      (σ : Automorphism frame val) (E : W → W → Prop) (a : W),
      Invariant σ.map E → σ.map a ≠ a → σ.map (σ.map a) = a →
      frame.access a (σ.map a) → Brute E frame a) ∧
  -- control 1: the twin model
  (¬ ∃ φ, Defines univ twinVal φ true) ∧ (¬ ∃ φ, Defines univ twinVal φ false) ∧
  (∀ choose : Frame Bool × Valuation Bool Unit → Bool,
      ¬ TruthCore.Mereology.Fission1397.Equivariant (transport swap) swap choose) ∧
  -- control 2 and the omission control: same unpointed data, different designation
  SameUnpointed (twin true) (twin false) ∧ (twin true).actual ≠ (twin false).actual ∧
  (∀ φ, ActuallyTrue (twin true) φ ↔ ActuallyTrue (twin false) φ) ∧
  SameUnpointed (asym true) (asym false) ∧ Defines univ asymVal p true ∧
  ActuallyTrue (asym true) p ∧ ¬ ActuallyTrue (asym false) p ∧
  PossibleFromActual (asym true) p ∧ PossibleFromActual (asym false) p ∧
  ¬ GloballyTrue (asym true) p ∧ ¬ GloballyTrue (asym false) p ∧
  -- control 3: explanatory assignments on one frame
  ¬ Invariant swap pointer ∧ Selected pointer univ true ∧
  Brute (fun _ _ => False) univ true ∧ Brute (byAtom twinVal) univ true ∧
  Selected (byAtom asymVal) univ true ∧
  -- the necessity branch is occupied
  NoRival solo () ∧
  -- control 4: observer question versus selection demand
  Indexical (id : Bool → Bool) ∧ (∀ a, ObserverAnswered (id : Bool → Bool) a) ∧
  SelectionMet (· = true) true ∧ ¬ SelectionMet (· = true) false ∧
  (∀ a : Bool, ¬ SelectionMet (fun _ => False) a)

end TruthCore.Modal.PointedActuality
