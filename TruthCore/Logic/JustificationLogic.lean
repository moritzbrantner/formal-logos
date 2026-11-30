module

public import TruthCore.Logic.Doxastic

/-!
# A minimal justification-logic layer (#2054)

Analyst formulation; attribution deferred. Explicit evidence terms are built
from variables and constants by application `·` and sum `+`. A Fitting-style
model keeps two things apart:

* `admits w t A`, the evidence function: at `w` the term `t` is admissible
  evidence for the formula `A`;
* `Sat M w (t : A)`, truth of the evidence statement: `t` is admissible for
  `A` at `w` and `A` holds at every alternative of `w`.

The evidence function is a supplied relation. Its closure under application,
sum and the constant specification is an explicit model condition, never part
of the meaning of `admits`. A constant specification `cs c A` names which
constants evidence which formulas; nothing makes every derivable formula
evidenced for an agent (`derivableWithoutEvidence`). Factivity is the frame
condition of reflexivity, introspection a separate profile with its own checker
operation and frame conditions.

A formal evidence term is not an actual epistemic reason, nor a measure of a
reason's force. The bridge to the thin F6 relation `Reason` and to belief in
`Doxastic` is the separately named condition `EvidenceReasonBridge`; no theorem
here assumes it. The propositional base is the intuitionistic implicational
fragment (K, S, ex falso, modus ponens), chosen to keep the layer zero-axiom:
soundness is proved for a proper subsystem of classical J_CS, without Peirce's
law, `¬¬A → A` and the theorems that need them. Internalization and the passage
from an axiomatically appropriate specification to `CSValidIn` are not
formalized here.
-/

@[expose] public section

namespace TruthCore.Logic.JustificationLogic

open TruthCore.Modal

/-- Evidence terms: variables, constants, application and sum. -/
inductive Term (Var Const : Type) where
  | var : Var → Term Var Const
  | const : Const → Term Var Const
  | app : Term Var Const → Term Var Const → Term Var Const
  | sum : Term Var Const → Term Var Const → Term Var Const

/-- Formulas with evidence statements `ev t A` (read `t : A`). -/
inductive Formula (Atom Var Const : Type) where
  | atom : Atom → Formula Atom Var Const
  | falsum : Formula Atom Var Const
  | imp : Formula Atom Var Const → Formula Atom Var Const → Formula Atom Var Const
  | ev : Term Var Const → Formula Atom Var Const → Formula Atom Var Const

variable {W Atom Var Const : Type}

/-- A single-agent Fitting model: alternatives, atomic valuation and an
admissible-evidence relation, all supplied independently. -/
structure Model (W Atom Var Const : Type) where
  frame : Frame W
  val : W → Atom → Prop
  admits : W → Term Var Const → Formula Atom Var Const → Prop

/-- Truth at a world. `t : A` needs both admissibility and truth of `A` at
every alternative; admissibility alone is not truth of the evidence statement. -/
def Sat (M : Model W Atom Var Const) : W → Formula Atom Var Const → Prop
  | w, .atom p => M.val w p
  | _, .falsum => False
  | w, .imp A B => Sat M w A → Sat M w B
  | w, .ev t A => M.admits w t A ∧ ∀ v, M.frame.access w v → Sat M v A

/-- A constant specification: which constant is evidence for which formula. -/
abbrev ConstSpec (Atom Var Const : Type) := Const → Formula Atom Var Const → Prop

/-- Application closure of the evidence function. -/
def AppClosed (M : Model W Atom Var Const) : Prop :=
  ∀ w s t A B, M.admits w s (.imp A B) → M.admits w t A → M.admits w (.app s t) B

/-- Sum closure of the evidence function. -/
def SumClosed (M : Model W Atom Var Const) : Prop :=
  ∀ w s t A, (M.admits w s A ∨ M.admits w t A) → M.admits w (.sum s t) A

/-- The model admits each specified constant for its formula at every world. -/
def RespectsCS (M : Model W Atom Var Const) (cs : ConstSpec Atom Var Const) : Prop :=
  ∀ w c A, cs c A → M.admits w (.const c) A

/-- The specified formulas hold throughout the model. An explicit hypothesis,
standing in for an axiomatically appropriate specification. -/
def CSValidIn (M : Model W Atom Var Const) (cs : ConstSpec Atom Var Const) : Prop :=
  ∀ c A, cs c A → ∀ w, Sat M w A

/-- The nonfactive J-profile relative to a constant specification. -/
def JModel (M : Model W Atom Var Const) (cs : ConstSpec Atom Var Const) : Prop :=
  AppClosed M ∧ SumClosed M ∧ RespectsCS M cs

/-- The Hilbert system J_CS over the intuitionistic implicational base: a proper
subsystem of classical J_CS (no Peirce's law, no `¬¬A → A`). -/
inductive Proves (cs : ConstSpec Atom Var Const) : Formula Atom Var Const → Prop
  | k (A B) : Proves cs (.imp A (.imp B A))
  | s (A B C) : Proves cs (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | efq (A) : Proves cs (.imp .falsum A)
  | application (s t A B) :
      Proves cs (.imp (.ev s (.imp A B)) (.imp (.ev t A) (.ev (.app s t) B)))
  | sumLeft (s t A) : Proves cs (.imp (.ev s A) (.ev (.sum s t) A))
  | sumRight (s t A) : Proves cs (.imp (.ev t A) (.ev (.sum s t) A))
  | constant {c A} : cs c A → Proves cs (.ev (.const c) A)
  | mp {A B} : Proves cs (.imp A B) → Proves cs A → Proves cs B

section Soundness

variable (M : Model W Atom Var Const)

theorem application_sound (h : AppClosed M) (w : W) (s t : Term Var Const)
    (A B : Formula Atom Var Const) :
    Sat M w (.ev s (.imp A B)) → Sat M w (.ev t A) → Sat M w (.ev (.app s t) B) :=
  fun ⟨hs, hsA⟩ ⟨ht, htA⟩ => ⟨h w s t A B hs ht, fun v hv => hsA v hv (htA v hv)⟩

theorem sumLeft_sound (h : SumClosed M) (w : W) (s t : Term Var Const)
    (A : Formula Atom Var Const) :
    Sat M w (.ev s A) → Sat M w (.ev (.sum s t) A) :=
  fun ⟨hs, hA⟩ => ⟨h w s t A (Or.inl hs), hA⟩

theorem sumRight_sound (h : SumClosed M) (w : W) (s t : Term Var Const)
    (A : Formula Atom Var Const) :
    Sat M w (.ev t A) → Sat M w (.ev (.sum s t) A) :=
  fun ⟨ht, hA⟩ => ⟨h w s t A (Or.inr ht), hA⟩

theorem constant_sound (cs : ConstSpec Atom Var Const) (h : RespectsCS M cs)
    (hValid : CSValidIn M cs) {c : Const} {A : Formula Atom Var Const} (hc : cs c A)
    (w : W) : Sat M w (.ev (.const c) A) :=
  ⟨h w c A hc, fun v _ => hValid c A hc v⟩

/-- Soundness of J_CS relative to explicit evidence closure and a constant
specification whose formulas hold in the model. -/
theorem soundness (cs : ConstSpec Atom Var Const) (hJ : JModel M cs)
    (hValid : CSValidIn M cs) {A : Formula Atom Var Const} (hA : Proves cs A) :
    ∀ w, Sat M w A := by
  induction hA with
  | k A B => exact fun _ a _ => a
  | s A B C => exact fun _ f g a => f a (g a)
  | efq A => exact fun _ h => h.elim
  | application s t A B => exact fun w => application_sound M hJ.1 w s t A B
  | sumLeft s t A => exact fun w => sumLeft_sound M hJ.2.1 w s t A
  | sumRight s t A => exact fun w => sumRight_sound M hJ.2.1 w s t A
  | constant hc => exact constant_sound M cs hJ.2.2 hValid hc
  | mp _ _ ihAB ihA => exact fun w => ihAB w (ihA w)

/-- The factive (JT) profile: reflexive alternatives make `t : A → A` true. -/
theorem factive_of_reflexive (h : Reflexive M.frame) (w : W) (t : Term Var Const)
    (A : Formula Atom Var Const) : Sat M w (.ev t A) → Sat M w A :=
  fun ⟨_, hA⟩ => hA w (h w)

/-- Admissibility persists along alternatives (needed only for introspection). -/
def Monotone : Prop :=
  ∀ w v t A, M.frame.access w v → M.admits w t A → M.admits v t A

/-- Optional positive introspection with a supplied checker operation `chk`. -/
def Introspective (chk : Term Var Const → Term Var Const) : Prop :=
  ∀ w t A, M.admits w t A → M.admits w (chk t) (.ev t A)

/-- The J4-style profile: transitivity, monotonicity and the checker clause make
`t : A → chk t : (t : A)` true. -/
theorem introspection_sound (chk : Term Var Const → Term Var Const)
    (hT : Transitive M.frame) (hM : Monotone M) (hI : Introspective M chk)
    (w : W) (t : Term Var Const) (A : Formula Atom Var Const) :
    Sat M w (.ev t A) → Sat M w (.ev (chk t) (.ev t A)) :=
  fun ⟨ht, hA⟩ => ⟨hI w t A ht, fun v hv =>
    ⟨hM w v t A hv ht, fun u hu => hA u (hT w v u hv hu)⟩⟩

end Soundness

/-! ## Generated evidence: none from an empty base; each generated term contains a base term -/

/-- `u` occurs in `t` as a subterm. -/
inductive Occurs : Term Var Const → Term Var Const → Prop
  | refl (u) : Occurs u u
  | appLeft {u s} (t) : Occurs u s → Occurs u (.app s t)
  | appRight {u t} (s) : Occurs u t → Occurs u (.app s t)
  | sumLeft {u s} (t) : Occurs u s → Occurs u (.sum s t)
  | sumRight {u t} (s) : Occurs u t → Occurs u (.sum s t)

/-- The least evidence relation containing a supplied base and closed under
application and sum. -/
inductive Generated (base : Term Var Const → Formula Atom Var Const → Prop) :
    Term Var Const → Formula Atom Var Const → Prop
  | base {t A} : base t A → Generated base t A
  | app {s t A B} : Generated base s (.imp A B) → Generated base t A →
      Generated base (.app s t) B
  | sumLeft {s A} (t) : Generated base s A → Generated base (.sum s t) A
  | sumRight {t A} (s) : Generated base t A → Generated base (.sum s t) A

/-- Each generated evidence term contains some base term. The base term's
formula need not bear on the generated formula: application does yield evidence
for new formulas. -/
theorem generated_traces {base : Term Var Const → Formula Atom Var Const → Prop}
    {t : Term Var Const} {A : Formula Atom Var Const} (h : Generated base t A) :
    ∃ u B, base u B ∧ Occurs u t := by
  induction h with
  | base hb => exact ⟨_, _, hb, .refl _⟩
  | app _ _ ih _ =>
      obtain ⟨u, B, hb, ho⟩ := ih
      exact ⟨u, B, hb, .appLeft _ ho⟩
  | sumLeft t _ ih =>
      obtain ⟨u, B, hb, ho⟩ := ih
      exact ⟨u, B, hb, .sumLeft t ho⟩
  | sumRight s _ ih =>
      obtain ⟨u, B, hb, ho⟩ := ih
      exact ⟨u, B, hb, .sumRight s ho⟩

/-- A model whose evidence at each world is generated from a world-indexed base. -/
def generatedModel (frame : Frame W) (val : W → Atom → Prop)
    (base : W → Term Var Const → Formula Atom Var Const → Prop) :
    Model W Atom Var Const :=
  ⟨frame, val, fun w => Generated (base w)⟩

theorem generated_jmodel (frame : Frame W) (val : W → Atom → Prop)
    (base : W → Term Var Const → Formula Atom Var Const → Prop)
    (cs : ConstSpec Atom Var Const) (hcs : ∀ w c A, cs c A → base w (.const c) A) :
    JModel (generatedModel frame val base) cs :=
  ⟨fun _ _ _ _ _ hs ht => .app hs ht,
   fun _ _ t _ h => h.elim (fun hs => .sumLeft t hs) (fun ht => .sumRight _ ht),
   fun w c A hc => .base (hcs w c A hc)⟩

/-- Generated evidence is the least closed evidence containing its base. -/
theorem generated_least (M : Model W Atom Var Const) (hApp : AppClosed M)
    (hSum : SumClosed M) (w : W) (base : Term Var Const → Formula Atom Var Const → Prop)
    (hBase : ∀ t A, base t A → M.admits w t A) {t : Term Var Const}
    {A : Formula Atom Var Const} (h : Generated base t A) : M.admits w t A := by
  induction h with
  | base hb => exact hBase _ _ hb
  | app _ _ ihs iht => exact hApp w _ _ _ _ ihs iht
  | sumLeft t _ ih => exact hSum w _ t _ (Or.inl ih)
  | sumRight s _ ih => exact hSum w s _ _ (Or.inr ih)

/-! ## Evidence nihilism inside the formal layer -/

/-- The atom `n` says, at each world, that no term is admissible for anything. -/
def ExpressesEvidenceNihilism (M : Model W Atom Var Const) (n : Atom) : Prop :=
  ∀ w, M.val w n ↔ ∀ t A, ¬ M.admits w t A

/-- Formal retorsion: where the world is among its own alternatives, no term
is true evidence for evidence nihilism there. -/
theorem factive_retorsion (M : Model W Atom Var Const) (n : Atom)
    (hExpr : ExpressesEvidenceNihilism M n) (w : W) (hRefl : M.frame.access w w)
    (t : Term Var Const) : ¬ Sat M w (.ev t (.atom n)) :=
  fun ⟨ht, hn⟩ => (hExpr w).1 (hn w hRefl) t _ ht

/-- A constant specification with any entry refutes evidence nihilism at
every world of a model respecting it. The refutation comes from the supplied
specification, not from application or sum. -/
theorem cs_refutes_evidenceNihilism (M : Model W Atom Var Const)
    (cs : ConstSpec Atom Var Const) (hcs : RespectsCS M cs) {c : Const}
    {A : Formula Atom Var Const} (hc : cs c A) (n : Atom)
    (hExpr : ExpressesEvidenceNihilism M n) (w : W) : ¬ M.val w n :=
  fun hn => (hExpr w).1 hn (.const c) A (hcs w c A hc)

/-! ## The named bridge to thin reasons; not assumed -/

/-- Named bridge: at `w`, each true evidence statement of the model gives agent
`a` a thin F6 reason to believe the interpreted content. A substantive premise. -/
def EvidenceReasonBridge {Agent Content : Type} (M : Model W Atom Var Const) (w : W)
    (Reason : Agent → Content → Prop) (a : Agent)
    (interp : Formula Atom Var Const → Content) : Prop :=
  ∀ t A, Sat M w (.ev t A) → Reason a (interp A)

/-! ## Finite models -/

/-- Three worlds for the introspection control. -/
inductive W3 where
  | a | b | c

/-- `a → b → c` without `a → c`. -/
def chain : Frame W3 := ⟨fun w v => (w = .a ∧ v = .b) ∨ (w = .b ∧ v = .c)⟩

/-- Every term evidences everything: the closure and checker clauses hold
trivially, so only the frame decides introspection. -/
def chainModel : Model W3 Unit Unit Unit :=
  ⟨chain, fun w _ => w ≠ .c, fun _ _ _ => True⟩

/-- No evidence anywhere; `()` is true exactly at `true`. -/
def emptyModel (frame : Frame Bool) : Model Bool Unit Unit Unit :=
  generatedModel frame (fun w _ => w = true) (fun _ _ _ => False)

/-- The variable `()` evidences the atom at every world. -/
def varModel (frame : Frame Bool) : Model Bool Unit Unit Unit :=
  generatedModel frame (fun w _ => w = true)
    (fun _ t A => t = .var () ∧ A = .atom ())

/-- Identity alternatives (reflexive, factive). -/
def idFrame : Frame Bool := ⟨Eq⟩

/-- Every world takes only `true` as alternative (nonreflexive at `false`). -/
def towardTrue : Frame Bool := ⟨fun _ v => v = true⟩

/-- Evidence nihilism expressed by the atom: everything is admissible at
`false`, nothing at `true`; `false` sees only `true`. -/
def nihilismControl : Model Bool Unit Unit Unit :=
  ⟨towardTrue, fun w _ => w = true, fun w _ _ => w = false⟩

/-- No admissible evidence anywhere and the nihilism atom true everywhere. -/
def nihilismHolds : Model Bool Unit Unit Unit :=
  ⟨idFrame, fun _ _ => True, fun _ _ _ => False⟩

/-- The selected atom as a world predicate, for belief and knowledge. -/
def atomTruth (M : Model W Atom Var Const) (p : Atom) : W → Prop :=
  fun w => Sat M w (.atom p)

abbrev x : Term Unit Unit := .var ()
abbrev p : Formula Unit Unit Unit := .atom ()

/-- Fixed belief alternatives: only `true`. KD45 by `Doxastic.fixedKD45`. -/
def believerAt (actual : Bool) : Doxastic.Context Unit Bool :=
  ⟨fun _ => Doxastic.fixed (· = true), actual⟩

/-- Fixed belief alternatives: both worlds (withholds on the atom). -/
def withholderAt (actual : Bool) : Doxastic.Context Unit Bool :=
  ⟨fun _ => Doxastic.fixed (fun _ => True), actual⟩

/-! ## Certified boundary -/

/-- The core laws, quantified over every model:
(1) soundness of J_CS relative to closure and a model-valid specification;
(2) factivity from reflexivity; (3) introspection from transitivity,
monotonicity and the checker clause; (4) traceability of generated evidence. -/
def CoreLaws : Prop :=
  (∀ (W Atom Var Const : Type) (M : Model W Atom Var Const) (cs : ConstSpec Atom Var Const),
    JModel M cs → CSValidIn M cs → ∀ A, Proves cs A → ∀ w, Sat M w A) ∧
  (∀ (W Atom Var Const : Type) (M : Model W Atom Var Const), Reflexive M.frame →
    ∀ w t A, Sat M w (.ev t A) → Sat M w A) ∧
  (∀ (W Atom Var Const : Type) (M : Model W Atom Var Const)
    (chk : Term Var Const → Term Var Const),
    Transitive M.frame → Monotone M → Introspective M chk →
    ∀ w t A, Sat M w (.ev t A) → Sat M w (.ev (chk t) (.ev t A))) ∧
  (∀ (Atom Var Const : Type) (base : Term Var Const → Formula Atom Var Const → Prop) t A,
    Generated base t A → ∃ u B, base u B ∧ Occurs u t)

/-- Profile controls: nonfactive J-evidence (true evidence statement, false
content); introspection failing without transitivity although closure,
monotonicity and the checker clause hold; a derivable formula with no
evidence term in a closed model with empty specification (with an empty
specification, derivability does not give evidence; internalization for an
appropriate specification is not formalized). -/
def ProfileControls : Prop :=
  (JModel (varModel towardTrue) (fun _ _ => False) ∧
    Sat (varModel towardTrue) false (.ev x p) ∧ ¬ Sat (varModel towardTrue) false p) ∧
  (JModel chainModel (fun _ _ => False) ∧ Monotone chainModel ∧
    Introspective chainModel id ∧ ¬ Transitive chainModel.frame ∧
    Sat chainModel .a (.ev x p) ∧ ¬ Sat chainModel .a (.ev x (.ev x p))) ∧
  (JModel (emptyModel idFrame) (fun _ _ => False) ∧
    Proves (fun _ _ => False) (.imp .falsum p : Formula Unit Unit Unit) ∧
    ∀ w t, ¬ Sat (emptyModel idFrame) w (.ev t (.imp .falsum p)))

/-- The three cases. (i) Same truth and KD45 belief, different evidence: true
belief with no evidence term, and true belief with a true evidence statement.
(ii) A true evidence statement under reflexive (factive) alternatives whose
content the agent withholds; the Doxastic belief relation is independent of the
Fitting alternatives (with identified frames, `beliefOfEvidence_identified`
shows evidence entails belief).
(iii) A formally evidenced (EVIDENCE_FOR_BELIEF_1) false belief, hence known
under no reflexive epistemic frame (immediate from falsity). -/
def ThreeCases : Prop :=
  (JModel (emptyModel idFrame) (fun _ _ => False) ∧
    Doxastic.Believes (believerAt true) () (atomTruth (emptyModel idFrame) ()) true ∧
    Sat (emptyModel idFrame) true p ∧ (∀ t, ¬ Sat (emptyModel idFrame) true (.ev t p)) ∧
    JModel (varModel idFrame) (fun _ _ => False) ∧
    Doxastic.Believes (believerAt true) () (atomTruth (varModel idFrame) ()) true ∧
    Sat (varModel idFrame) true (.ev x p)) ∧
  (Reflexive (varModel idFrame).frame ∧ Sat (varModel idFrame) true (.ev x p) ∧
    Sat (varModel idFrame) true p ∧
    Doxastic.Withholds (withholderAt true) () (atomTruth (varModel idFrame) ()) true) ∧
  (Sat (varModel towardTrue) false (.ev x p) ∧
    Doxastic.Believes (believerAt false) () (atomTruth (varModel towardTrue) ()) false ∧
    ¬ Sat (varModel towardTrue) false p ∧
    ∀ K : Frame Bool, Reflexive K →
      ¬ JustificationIntrospection.Knows K (atomTruth (varModel towardTrue) ()) false)

/-- The F6 boundary. (1) Formal retorsion: under local factivity no term is true
evidence for evidence nihilism. (2) Nonfactive control: a closed model in which
a term is true evidence for evidence nihilism at a world where it is false.
(3) Evidence nihilism can hold in a closed model with empty specification, with
no term evidencing it. (4) Any constant-specification entry refutes evidence
nihilism. (5) Generated evidence is nonempty only from a nonempty base.
(6) True evidence statements coexist with an empty thin reason relation, so the
evidence layer yields F6 only through `EvidenceReasonBridge`, which fails there. -/
def F6Boundary : Prop :=
  (∀ (W Atom Var Const : Type) (M : Model W Atom Var Const) (n : Atom),
    ExpressesEvidenceNihilism M n → ∀ w, M.frame.access w w →
      ∀ t, ¬ Sat M w (.ev t (.atom n))) ∧
  (JModel nihilismControl (fun _ _ => False) ∧ ExpressesEvidenceNihilism nihilismControl () ∧
    Sat nihilismControl false (.ev x p) ∧ ¬ Sat nihilismControl false p) ∧
  (JModel nihilismHolds (fun _ _ => False) ∧ Reflexive nihilismHolds.frame ∧
    ExpressesEvidenceNihilism nihilismHolds () ∧ (∀ w, Sat nihilismHolds w p) ∧
    ∀ w t, ¬ Sat nihilismHolds w (.ev t p)) ∧
  (∀ (W Atom Var Const : Type) (M : Model W Atom Var Const) (cs : ConstSpec Atom Var Const)
    (c : Const) (A : Formula Atom Var Const) (n : Atom),
    RespectsCS M cs → cs c A → ExpressesEvidenceNihilism M n → ∀ w, ¬ M.val w n) ∧
  (∀ (Atom Var Const : Type) (base : Term Var Const → Formula Atom Var Const → Prop),
    (∃ t A, Generated base t A) → ∃ t A, base t A) ∧
  (Sat (varModel idFrame) true (.ev x p) ∧
    EpistemicReasons.EpistemicNihilism (fun (_ : Unit) (_ : Formula Unit Unit Unit) => False) ∧
    ¬ EvidenceReasonBridge (varModel idFrame) true
      (fun (_ : Unit) (_ : Formula Unit Unit Unit) => False) () id)

/-- Identified-frames control for case (ii): if the agent's Doxastic belief
alternatives are the Fitting alternatives, a true evidence statement entails
belief in its content. Case (ii) needs the two relations to differ. -/
theorem beliefOfEvidence_identified {Agent : Type} (M : Model W Atom Var Const)
    (c : Doxastic.Context Agent W) (a : Agent) (hId : c.belief a = M.frame) (w : W)
    (t : Term Var Const) (A : Formula Atom Var Const) (h : Sat M w (.ev t A)) :
    Doxastic.Believes c a (fun v => Sat M v A) w := by
  intro v hv
  rw [hId] at hv
  exact h.2 v hv

/-- The registered certificate: core laws, profile controls, three cases and
the F6 boundary. -/
def Certificate : Prop := CoreLaws ∧ ProfileControls ∧ ThreeCases ∧ F6Boundary

/-- Under the named bridge, a true evidence statement yields thin F6. The proof
is the bridge applied once; it is a transcription and not a registered result. -/
theorem reasons_of_bridge {Agent Content : Type} (M : Model W Atom Var Const) (w : W)
    (Reason : Agent → Content → Prop) (a : Agent)
    (interp : Formula Atom Var Const → Content)
    (hBridge : EvidenceReasonBridge M w Reason a interp) {t : Term Var Const}
    {A : Formula Atom Var Const} (h : Sat M w (.ev t A)) :
    EpistemicReasons.ThereAreEpistemicReasons Reason :=
  ⟨a, interp A, hBridge t A h⟩

/-! ## Proofs of the certified parts -/

theorem coreLaws : CoreLaws :=
  ⟨fun _ _ _ _ M cs hJ hV _ hA => soundness M cs hJ hV hA,
   fun _ _ _ _ M hR w t A => factive_of_reflexive M hR w t A,
   fun _ _ _ _ M chk hT hM hI w t A => introspection_sound M chk hT hM hI w t A,
   fun _ _ _ _ _ _ h => generated_traces h⟩

theorem emptySpec_jmodel_var (frame : Frame Bool) :
    JModel (varModel frame) (fun _ _ => False) :=
  generated_jmodel _ _ _ _ (fun _ _ _ h => h.elim)

theorem emptySpec_jmodel_empty (frame : Frame Bool) :
    JModel (emptyModel frame) (fun _ _ => False) :=
  generated_jmodel _ _ _ _ (fun _ _ _ h => h.elim)

theorem var_admits (frame : Frame Bool) (w : Bool) :
    (varModel frame).admits w x p :=
  Generated.base ⟨rfl, rfl⟩

theorem empty_admits_nothing (frame : Frame Bool) (w : Bool) (t : Term Unit Unit)
    (A : Formula Unit Unit Unit) : ¬ (emptyModel frame).admits w t A := by
  intro h
  obtain ⟨_, _, hb, _⟩ := generated_traces h
  exact hb

theorem chain_not_transitive : ¬ Transitive chain := by
  intro h
  rcases h .a .b .c (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with ⟨_, h⟩ | ⟨h, _⟩
  · cases h
  · cases h

theorem profileControls : ProfileControls := by
  refine ⟨⟨emptySpec_jmodel_var _, ⟨var_admits _ _, fun v hv => hv⟩, Bool.noConfusion⟩,
    ⟨⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ h => h.elim⟩,
      fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial, chain_not_transitive, ?_, ?_⟩,
    ⟨emptySpec_jmodel_empty _, Proves.efq _, fun w t h => empty_admits_nothing _ w t _ h.1⟩⟩
  · refine ⟨trivial, fun v hv => ?_⟩
    rcases hv with ⟨_, rfl⟩ | ⟨h, _⟩
    · exact W3.noConfusion
    · cases h
  · intro h
    have hb := h.2 .b (Or.inl ⟨rfl, rfl⟩)
    exact hb.2 .c (Or.inr ⟨rfl, rfl⟩) rfl

theorem threeCases : ThreeCases := by
  refine ⟨⟨emptySpec_jmodel_empty _, fun v hv => hv, rfl,
      fun t h => empty_admits_nothing _ true t _ h.1,
      emptySpec_jmodel_var _, fun v hv => hv, ⟨var_admits _ _, fun v hv => hv ▸ rfl⟩⟩,
    ⟨fun _ => rfl, ⟨var_admits _ _, fun v hv => hv ▸ rfl⟩, rfl,
      fun h => Bool.noConfusion (h false trivial),
      fun h => h true trivial rfl⟩,
    ⟨⟨var_admits _ _, fun v hv => hv⟩, fun v hv => hv, Bool.noConfusion,
      fun K hK hk => Bool.noConfusion (hk false (hK false))⟩⟩

theorem f6Boundary : F6Boundary := by
  refine ⟨fun _ _ _ _ M n hExpr w hRefl t => factive_retorsion M n hExpr w hRefl t,
    ⟨⟨fun w _ _ _ _ h _ => h, fun _ _ _ _ h => h.elim id id, fun _ _ _ h => h.elim⟩,
      fun w => ⟨fun hw t A hA => Bool.noConfusion (hw.symm.trans hA),
        fun h => ?_⟩, ⟨rfl, fun v hv => hv⟩, Bool.noConfusion⟩,
    ⟨⟨fun _ _ _ _ _ h _ => h, fun _ _ _ _ h => h.elim id id, fun _ _ _ h => h.elim⟩,
      fun _ => rfl, fun _ => ⟨fun _ _ _ h => h, fun _ => trivial⟩, fun _ => trivial,
      fun _ _ h => h.1⟩,
    fun _ _ _ _ M cs c A n hcs hc hExpr w => cs_refutes_evidenceNihilism M cs hcs hc n hExpr w,
    fun _ _ _ _ ⟨_, _, h⟩ => by
      obtain ⟨u, B, hb, _⟩ := generated_traces h
      exact ⟨u, B, hb⟩,
    ⟨⟨var_admits _ _, fun v hv => hv ▸ rfl⟩, fun _ _ h => h,
      fun hBridge => hBridge x p ⟨var_admits _ _, fun v hv => hv ▸ rfl⟩⟩⟩
  cases w
  · exact absurd rfl (h x p)
  · rfl

end TruthCore.Logic.JustificationLogic
