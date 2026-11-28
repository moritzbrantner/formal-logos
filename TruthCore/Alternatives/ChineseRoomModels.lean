module

public import TruthCore.Alternatives.ChineseRoom

/-!
Finite models for the Chinese-room controls (`ChineseRoomControls`). Each is a
formal interpretation of the frame, not a claim about metaphysical
possibility. Kept apart from the result Solution so that the frozen Challenge
imports them rather than copying them.

In the room models `power` and `func` are the same map, so biological
naturalism and teleosemantic physicalism coincide there by construction; the
swampman models are where they come apart.
-/

@[expose] public section

namespace TruthCore.Alternatives.ChineseRoom.Models

open TruthCore.Alternatives.ChineseRoom


/-- Bearers of the finite models: two native speakers, the man in the room, the
system he runs, his notes, an intrinsic duplicate of a speaker with no history
(swampman), and an altogether immaterial bearer. -/
inductive RoomBearer
  | speaker | speaker2 | man | sys | notes | swamp | god
  deriving DecidableEq

/-- A static program: one state that never changes. -/
def staticProgram : Program Bool := ⟨Unit, ⟨fun _ _ => (), (), ∅⟩⟩

/-- The rulebook program: two states, flipped by the symbol `true`. -/
def rulebookProgram : Program Bool := ⟨Bool, ⟨fun s a => xor s a, false, {true}⟩⟩

/-- The man's whole program on the symbol interface: the rulebook's state
together with a second component (a stand-in for his other competence) that the
symbol `false` toggles, so all four states are reachable. Same behaviour as the
rulebook (`wholeMan_sameBehaviour`), different transition structure
(`sameProgram_prog`). By Myhill–Nerode the difference can only be redundant,
behaviourally invisible structure: the second component never affects
acceptance. -/
def wholeManProgram : Program Bool :=
  ⟨Bool × Bool, ⟨fun p a => (xor p.1 a, xor p.2 (!a)), (false, false), {p | p.1 = true}⟩⟩

/-- The three programs, indexed. -/
def prog : Fin 3 → Program Bool
  | 0 => staticProgram
  | 1 => rulebookProgram
  | 2 => wholeManProgram

theorem static_staticProgram : Static staticProgram := fun _ _ => rfl

theorem not_static_rulebook : ¬ Static rulebookProgram := fun h => by
  have := h false true
  simp [rulebookProgram] at this

theorem not_equiv_unit_bool (g : Unit ≃ Bool) : False :=
  Bool.noConfusion (g.symm.injective (Subsingleton.elim (g.symm true) (g.symm false)))

theorem not_equiv_unit_pair (g : Unit ≃ Bool × Bool) : False :=
  absurd (g.symm.injective (Subsingleton.elim (g.symm (true, true)) (g.symm (false, false))))
    (by decide)

theorem not_equiv_bool_pair (g : Bool ≃ Bool × Bool) : False := by
  have inj : ∀ x y : Bool × Bool, g.symm x = g.symm y → x = y := fun _ _ h => g.symm.injective h
  cases h1 : g.symm (false, false) <;> cases h2 : g.symm (false, true) <;>
    cases h3 : g.symm (true, false) <;>
    first
    | exact absurd (inj _ _ (h1.trans h2.symm)) (by decide)
    | exact absurd (inj _ _ (h1.trans h3.symm)) (by decide)
    | exact absurd (inj _ _ (h2.trans h3.symm)) (by decide)

/-- Distinct indices give programs with no isomorphism (1, 2 and 4 states). -/
theorem sameProgram_prog {i j : Fin 3} (h : SameProgram (prog i) (prog j)) : i = j := by
  obtain ⟨g, -⟩ := h
  match i, j, g with
  | 0, 0, _ => rfl
  | 1, 1, _ => rfl
  | 2, 2, _ => rfl
  | 0, 1, g => exact (not_equiv_unit_bool g).elim
  | 1, 0, g => exact (not_equiv_unit_bool g.symm).elim
  | 0, 2, g => exact (not_equiv_unit_pair g).elim
  | 2, 0, g => exact (not_equiv_unit_pair g.symm).elim
  | 1, 2, g => exact (not_equiv_bool_pair g).elim
  | 2, 1, g => exact (not_equiv_bool_pair g.symm).elim

/-- The man's whole program tracks the rulebook in its first component. -/
theorem wholeMan_fst (w : List Bool) (a b : Bool) :
    (wholeManProgram.dfa.evalFrom (a, b) w).1 = rulebookProgram.dfa.evalFrom a w := by
  induction w generalizing a b with
  | nil => rfl
  | cons x w ih => exact ih _ _

/-- The man's whole program and the rulebook accept the same transcripts. -/
theorem wholeMan_sameBehaviour : SameBehaviour wholeManProgram rulebookProgram := by
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts]
  show (wholeManProgram.dfa.evalFrom (false, false) w).1 = true ↔
    rulebookProgram.dfa.evalFrom false w ∈ ({true} : Set Bool)
  rw [wholeMan_fst]
  exact Iff.rfl

/-- Same behaviour without the same program: one accepting state against two. -/
def oneState : Program Bool := ⟨Unit, ⟨fun _ _ => (), (), Set.univ⟩⟩
/-- Two states, each accepting, that alternate on `true`. -/
def twoState : Program Bool := ⟨Bool, ⟨fun s a => xor s a, false, Set.univ⟩⟩

theorem behaviour_not_program :
    SameBehaviour oneState twoState ∧ ¬ SameProgram oneState twoState := by
  constructor
  · ext w
    simp [oneState, twoState, DFA.mem_accepts]
  · rintro ⟨g, -⟩
    exact not_equiv_unit_bool g


/-- Class of each bearer's program in the systems-reply models. -/
def clsSystems : RoomBearer → Fin 3
  | .speaker => 1 | .speaker2 => 1 | .sys => 1 | .man => 2 | _ => 0

/-- The systems-reply model: the realized system runs the rulebook and
understands; the man's whole program differs from it. -/
def systemsModel : Frame RoomBearer Bool Unit Unit Unit where
  org b := prog (clsSystems b)
  power _ := ()
  func _ := ()
  realizedIn s x := s = .sys ∧ x = .man
  Understands b _ := clsSystems b = 1

theorem programFixes_of_cls {K E : Type} (F : Frame RoomBearer Bool Unit K E)
    (c : RoomBearer → Fin 3)
    (horg : ∀ b, F.org b = prog (c b)) (hU : ∀ b q, F.Understands b q ↔ c b = 1) :
    ProgramFixesUnderstanding F := by
  intro x y q h
  rw [horg, horg] at h
  have := sameProgram_prog h
  simp only [UnderstandsIntrinsically, hU, this]

/-- The internalization omission model: the man's notes are realized by him but
run the static program and understand nothing. -/
def notesModel : Frame RoomBearer Bool Unit Unit Unit where
  org b := prog (clsSystems b)
  power _ := ()
  func _ := ()
  realizedIn s x := s = .notes ∧ x = .man
  Understands b _ := clsSystems b = 1

/-- Causal-power and consumer-function profile of the room models: the two
speakers share one, the man has another, the rest a third. -/
def profileRoom : RoomBearer → ℕ
  | .speaker => 0 | .speaker2 => 0 | .man => 1 | .god => 3 | _ => 2

/-- Program class in the room models: the speakers and the man run the
rulebook (bearer identification), the altogether immaterial bearer is static. -/
def clsRoom : RoomBearer → Fin 3
  | .speaker => 1 | .speaker2 => 1 | .man => 1 | _ => 0

/-- The room model for (b) and (c): understanding follows the shared profile,
which the man lacks although he runs the speakers' program. -/
def roomModel : Frame RoomBearer Bool Unit ℕ ℕ where
  org b := prog (clsRoom b)
  power := profileRoom
  func := profileRoom
  realizedIn _ _ := False
  Understands b _ := profileRoom b = 0

/-- Swampman's intrinsic profile is a speaker's. -/
def powerSwamp : RoomBearer → ℕ
  | .speaker => 0 | .swamp => 0 | .man => 1 | _ => 2

/-- Swampman's consumer-function profile is the man's (no Chinese history). -/
def funcSwamp : RoomBearer → ℕ
  | .speaker => 0 | .swamp => 1 | .man => 1 | _ => 2

/-- Swampman understands: (b) holds and (c) fails. -/
def swampPowersModel : Frame RoomBearer Bool Unit ℕ ℕ where
  org b := prog (clsRoom b)
  power := powerSwamp
  func := funcSwamp
  realizedIn _ _ := False
  Understands b _ := powerSwamp b = 0

/-- Swampman does not understand: (c) holds and (b) fails. -/
def swampFunctionModel : Frame RoomBearer Bool Unit ℕ ℕ where
  org b := prog (clsRoom b)
  power := powerSwamp
  func := funcSwamp
  realizedIn _ _ := False
  Understands b _ := funcSwamp b = 0

theorem causalPowersFix_of_eq {Q : Type} (F : Frame RoomBearer Bool Q ℕ ℕ)
    (h : ∀ b q, F.Understands b q ↔ F.power b = 0) : CausalPowersFixUnderstanding F := by
  intro x y q hxy
  simp only [UnderstandsIntrinsically, h, hxy]

theorem consumerFix_of_eq {Q : Type} (F : Frame RoomBearer Bool Q ℕ ℕ)
    (h : ∀ b q, F.Understands b q ↔ F.func b = 0) : ConsumerFunctionFixesUnderstanding F := by
  intro x y q hxy
  simp only [UnderstandsIntrinsically, h, hxy]

theorem causalPowersFix_of_factor {Q : Type} (F : Frame RoomBearer Bool Q ℕ ℕ) (P : ℕ → Q → Prop)
    (h : ∀ b q, F.Understands b q ↔ P (F.power b) q) : CausalPowersFixUnderstanding F := by
  intro x y q hxy
  simp only [UnderstandsIntrinsically, h, hxy]

theorem consumerFix_of_factor {Q : Type} (F : Frame RoomBearer Bool Q ℕ ℕ) (P : ℕ → Q → Prop)
    (h : ∀ b q, F.Understands b q ↔ P (F.func b) q) : ConsumerFunctionFixesUnderstanding F := by
  intro x y q hxy
  simp only [UnderstandsIntrinsically, h, hxy]

/-- Intellect in the grade models: the humans (and, in the second, the
altogether immaterial bearer). -/
def humanIntellect (b : RoomBearer) : Prop := b = .speaker ∨ b = .speaker2 ∨ b = .man

/-- Everything except `god` is a matter-form composite. -/
def composite (b : RoomBearer) : Prop := b ≠ .god

/-- The system is a component of the man; nothing else is a component. -/
def componentRoom (s x : RoomBearer) : Prop := s = .sys ∧ x = .man

/-- `god` is at the top grade; every bearer is at its own grade. -/
def gradeRoom (x y : RoomBearer) : Prop := x = .god ∨ x = y


/-- All four states of the man's whole program are reachable from its start. -/
theorem wholeMan_reachable :
    ∀ s : Bool × Bool, ∃ w, wholeManProgram.dfa.evalFrom (false, false) w = s
  | (false, false) => ⟨[], rfl⟩
  | (false, true) => ⟨[false], rfl⟩
  | (true, true) => ⟨[false, true], rfl⟩
  | (true, false) => ⟨[true], rfl⟩

/-- Joint model of the inheritance refutation's four premises. In this model
the bearer named `speaker2` plays the realized system: it runs the rulebook in
the man and does not understand, so program functionalism fails there. -/
def inheritanceModel : Frame RoomBearer Bool Unit Unit Unit where
  org b := prog (clsRoom b)
  power _ := ()
  func _ := ()
  realizedIn s x := s = .speaker2 ∧ x = .man
  Understands b _ := b = .speaker

/-- Profile of the bridge models: the speakers share one, the man another, the
altogether immaterial bearer a fourth, the rest a third. -/
def profileBridge : RoomBearer → ℕ
  | .speaker => 0 | .speaker2 => 0 | .man => 1 | .god => 3 | _ => 2

/-- Bridge model where grade closure fails: content `true` is Chinese, content
`false` some other content (English). Exactly the humans understand
something, and exactly they have intellect. -/
def bridgeFailModel : Frame RoomBearer Bool Bool ℕ ℕ where
  org b := prog (clsRoom b)
  power := profileBridge
  func := profileBridge
  realizedIn _ _ := False
  Understands b q :=
    (q = true ∧ profileBridge b = 0) ∨ (q = false ∧ (profileBridge b = 0 ∨ profileBridge b = 1))

/-- Bridge model where grade closure holds: as above, and the altogether
immaterial bearer understands the other content. -/
def bridgeHoldModel : Frame RoomBearer Bool Bool ℕ ℕ where
  org b := prog (clsRoom b)
  power := profileBridge
  func := profileBridge
  realizedIn _ _ := False
  Understands b q :=
    (q = true ∧ profileBridge b = 0) ∨
      (q = false ∧ (profileBridge b = 0 ∨ profileBridge b = 1 ∨ profileBridge b = 3))

/-- Intellect in the second bridge model: the humans and the altogether
immaterial bearer. -/
def humanOrGodIntellect (b : RoomBearer) : Prop := humanIntellect b ∨ b = .god

/-- Unfold the finite models and decide. -/
scoped macro "room_simp" : tactic => `(tactic| simp [RoomVerdict, SpeakerUnderstands,
  UnderstandsIntrinsically, systemsModel, notesModel, roomModel, swampPowersModel,
  swampFunctionModel, clsSystems, clsRoom, profileRoom, powerSwamp, funcSwamp, humanIntellect,
  composite, componentRoom, gradeRoom, AltogetherImmaterial, inheritanceModel, profileBridge,
  bridgeFailModel, bridgeHoldModel, humanOrGodIntellect])


end TruthCore.Alternatives.ChineseRoom.Models
