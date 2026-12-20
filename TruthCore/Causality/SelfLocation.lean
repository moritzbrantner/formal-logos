module

public import TruthCore.Causality.EndSetting

/-! Analyst comparison for #143. Attribution deferred. A probe compares
two assignments in EndSetting, with no change of executor. Its subject
is one candidate whose instruction changes. Other instructions may change
too. The comparison presupposes no temporal or metaphysical possibility
of a change in a pure-act giver. -/

@[expose] public section
namespace TruthCore.Causality.SelfLocation
open EsseCauseEfficiency (EfficiencyProfile)
open GiverAccess (givers)
open TruthCore.Latin.Aquinas.SummaTheologiae (PureAct)
open TruthCore.Logic.CorrectionCriterion (AdmitsCriterion)

variable {B P R D C E : Type}

/-- Recipient, subject and probe number select two assignments. -/
abbrev Plan (B : Type) := B → B → Bool → Set B × Set B

/-- Those switching to the first objective from the other one. -/
def changes (p : Set B × Set B) : Set B := p.2 \ p.1

/-- Both comparisons are available for each candidate and change
that candidate's own instruction in the specified direction. -/
def Protocol (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (trial : B → Set B → Prop) (plan : Plan B) : Prop :=
  ∀ x, q.InAct x q.esse → Participated x → ∀ a i,
    trial x (plan x a i).1 ∧ trial x (plan x a i).2 ∧ a ∈ changes (plan x a i)

/-- OPEN. No other candidate makes this switch in both probes of a
giver. The converse about the probes of other subjects is separate. -/
def Isolation (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (plan : Plan B) : Prop :=
  ∀ x, q.InAct x q.esse → Participated x → ∀ g ∈ givers q Total x,
    ∀ b, (∀ i, b ∈ changes (plan x g i)) → b = g

/-- The centered proposition for a given probe number. Evaluated at a,
the governing end switches to the first objective in a's comparison. -/
def response (plan : Plan B) (choose : B → B → Set B → Prop) (x d : B) (i : Bool) : Set B :=
  {a | choose x d (plan x a i).2 ∧ ¬ choose x d (plan x a i).1}

/-- OPEN. For some executor each such giver grasps the descriptive
restriction to those who switch whenever the governing end switches
in its probe. This does not require grasping a centered proposition. -/
def Reading (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (Has : B → D → Prop) (wisdom : D)
    (InPotency : B → R → Prop) (plan : Plan B) (choose : B → B → Set B → Prop)
    (only : B → Set B → C) (App Ground : B → C → Prop) : Prop :=
  ∀ g x, PureAct InPotency g → Has g wisdom → q.InAct x q.esse →
    Participated x → g ∈ givers q Total x → ∃ d, ∀ i, g ∈ response plan choose x d i →
      App g (only x (changes (plan x g i))) ∧ Ground g (only x (changes (plan x g i)))

/-- The subject's passive information and grounded grasp of positive
centered answers leave just itself as candidate. No closure of thought
under consequence, judgment of identity or assent is included. -/
def Locates (passive : B → E) (answer : Bool → Set B)
    (App Ground : B → Set B → Prop) (g : B) : Prop :=
  ∀ a, passive a = passive g →
    (∀ i, App g (answer i) → Ground g (answer i) → a ∈ answer i) → a = g

/-- Fix the giver and ask whose probes also switch that giver's
instruction. Compare all answers with those actually grasped. -/
def LocationLaw : Prop :=
  ∀ {B P R E : Type} (q : EfficiencyProfile B P R) (Participated : B → Prop)
    (Total : B → B → R → Prop) (trial : B → Set B → Prop) (plan : Plan B)
    (choose : B → B → Set B → Prop) (passive : B → E) (App Ground : B → Set B → Prop),
    EndSetting.Direction q Participated Total trial choose →
    Protocol q Participated trial plan → ∀ x, q.InAct x q.esse → Participated x →
    ∀ g ∈ givers q Total x, ∀ d,
      let ans := response plan choose x d
      (AdmitsCriterion (fun a => (passive a, fun i => a ∈ ans i)) (· = g) ↔
        ∀ a, passive a = passive g → (∀ i, g ∈ changes (plan x a i)) → a = g) ∧
      (Locates passive ans App Ground g ↔
        ∀ a, passive a = passive g →
          (∀ i, App g (ans i) → Ground g (ans i) → g ∈ changes (plan x a i)) → a = g)

namespace Control
open EndSetting.Control
open GiverAccess.Control
open TruthCore.Case.Catholicism (TransferRole)

/-- Each assignment isolates one of the three candidates other than
source on one side of the instruction split. -/
def admitted (S : Set Role) :=
  ∃ b : Role, b ≠ .source ∧ (S = {b} ∨ S = ({b} : Set Role)ᶜ)

/-- In the first comparison source and supporter switch together.
In the second, source and recipient switch together. The supporter
can repeat its first comparison instead of acting without source. -/
def first : Set Role × Set Role := ({.recipient}, ({.producer} : Set Role)ᶜ)
def second : Set Role × Set Role := ({.supporter}, ({.producer} : Set Role)ᶜ)
def probes (repeatFirst : Bool) : Plan Role
  | _, .source, false | _, .supporter, false => first
  | _, .source, true | _, .recipient, true => second
  | _, .supporter, true => if repeatFirst then first else ({.recipient}, {.supporter})
  | _, .recipient, false => ({.supporter}, {.recipient})
  | _, .producer, _ => ({.supporter}, {.producer})

def answer (r : Bool) := response (probes r) (policy .source) .producer .recipient

/-- Grounded grasp of the first centered answer alone or both positive
answers. App and basis here concern sets of centers, independently of
the earlier descriptive contents. -/
def grasps (r bothAnswers : Bool) (_ : Role) (S : Set Role) : Prop :=
  S = answer r false ∨ (bothAnswers = true ∧ S = answer r true)
def grounded (r bothAnswers : Bool) (a : Role) (S : Set Role) :=
  grasps r bothAnswers a S ∧ a ∈ S

def identifies (r bothAnswers : Bool) :=
  Locates descriptions (answer r) (grasps r bothAnswers) (grounded r bothAnswers) .source

def data (r : Bool) (a : Role) := (descriptions a, fun i => a ∈ answer r i)

def Tests : Prop :=
  NecessaryRootFork.ActualRoot RootPositiveIntellectWillControl.model false .source ∧
  TransferRole.source ∈ givers q total .producer ∧
  directs .source admitted ∧ ¬ conflicts admitted ∧ common joint ∧ joins joint ∧
  access joint ∧ knows joint ∧
  (∀ r, Protocol q participates (fun _ => admitted) (probes r) ∧
    Isolation q participates total (probes r) ∧
    Reading q participates total (has joint) () potency (probes r) (policy .source)
      claim (app joint) (basis joint) ∧
    grounded r false .source (answer r false) ∧
    (∀ i, grounded r true .source (answer r i))) ∧
  (∀ a, descriptions a = descriptions .source) ∧
  data true .supporter = data true .source ∧
  ¬ AdmitsCriterion (data true) (· = .source) ∧ ¬ identifies true true ∧
  AdmitsCriterion (data false) (· = .source) ∧ ¬ identifies false false ∧
  identifies false true

end Control
end TruthCore.Causality.SelfLocation
