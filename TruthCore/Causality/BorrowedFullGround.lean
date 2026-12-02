module

public import TruthCore.Causality.BorrowedRegionEntry
public import TruthCore.Causality.NecessarySupportCoverage
public import TruthCore.Explanation.ExistenceIngredient
public import TruthCore.Explanation.ExplanatoryClosure
public import TruthCore.Modern.Fine.PureLogicOfGround
public import TruthCore.Results.Explanation.ExplanatoryClosure.Solution
public import TruthCore.Results.Modern.Fine.StrictGroundAcyclic.Solution

/-! # Complete grounds that borrow the existence they explain (#2316)

Analyst formulation, attribution deferred. Reuses Fine's PLG derivability
(`PureLogicOfGround`, `strictIrrefl`), the full-supply calculus of #745
(`FullSupply`, `allMembers`, `full_joint`), the entry lemmas of
`BorrowedRegionEntry` and the mixed fact sort of `ExistenceIngredient`.

**Full grounds as supply.** `fullRecords S` reads each INITIAL weak or strict
full sequent `Δ ≤ C`/`Δ < C` of a presentation `S` as an admitted record with
all of `Δ` as members. Partial sequents admit no record.
`fullSupply_of_weakFull` and `weakFull_of_fullSupply` show that, for a
PLG-consistent `S`, a weak full ground of `a` whose antecedents all satisfy
`I` is derivable exactly when `a` has `FullSupply` from stops `I` through the
initial full records. `strictFull_iff_fullSupply` does the same for strict
full grounds with stops filtered to strict partial grounds of `a`
(`StrictStop`). The equivalence is syntactic: it says nothing about which
presentation is faithful, nor that any stop is metaphysically autonomous.
The empty antecedent set is allowed by PLG and is not excluded here.

**Borrowed region.** `BorrowedRegion S a` is the set of facts `f` with
`a ≼ f` derivable: facts that obtain at least partly in virtue of `a`. It
contains `a`, is forward-closed under initial full records, and contains no
strict partial ground of `a` when `S` is consistent. `NoIndependentEntry`
says that no member of the region is supplied from strict predecessors of
`a` by the full records that consume no member of the region. Then no strict
full ground of `a` is derivable (`noStrictFullGroundOfNoEntry`); conversely,
any strict full ground of `a` yields an entry `d` weakly equivalent to `a`
(`entryOfStrictFull`). Weak cycles, infinite strict descent elsewhere and
self-enabling records are not excluded.

**Route premises toward `NoNecessaryConcreteSelfSupport` (7ff89ef4).** Each is
an OPEN analyst bridge relating the selected relation `Profile.grounds` at a
necessary self-edge to an independently specified PLG presentation of
facts at that world. None identifies `grounds` with ground, and none is
established here.
-/

@[expose] public section

namespace TruthCore.Causality.BorrowedFullGround

open TruthCore.Modern.Fine.PureLogicOfGround
open TruthCore.Modern.Fine.PureLogicOfGround.Sequent
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply Trap)
open TruthCore.Causality.BorrowedRegionEntry
open TruthCore.Causality.ProductiveDeletion (withoutInputs SuppliedStep)
open TruthCore.Explanation.ExplanatoryClosure (allMembers FullSupply)
open TruthCore.Results.Explanation.ExplanatoryClosure (full_joint)
open TruthCore.Results.Modern.Fine.StrictGroundAcyclic (strictIrrefl)
open TruthCore.Causality.BruteFoundationBoundary (Profile)
open TruthCore.Causality.NecessarySupportCoverage (NoNecessaryConcreteSelfSupport)
open TruthCore.German.Kant.CosmologicalInference (NecessaryAt)
open TruthCore.Explanation.ExistenceIngredient (Fact positive)

variable {Atom : Type}

/-! ## Full grounds as supply -/

/-- Initial full sequents of `S` read as records: members are the whole
antecedent set; partial sequents admit no record. -/
def fullRecords (S : Set (Sequent Atom)) : Groups Atom (Set Atom × Atom) where
  contributors := Prod.fst
  enablers := fun _ => ∅
  effect := Prod.snd
  admitted := fun g => weakFull g.1 g.2 ∈ S ∨ strictFull g.1 g.2 ∈ S

/-- Stops for a strict full ground of `a`: inputs satisfying `I` that are
derivable strict partial grounds of `a`. -/
def StrictStop (S : Set (Sequent Atom)) (I : Atom → Prop) (a : Atom) (x : Atom) : Prop :=
  I x ∧ StrictlyGrounds S x a

private def FullInv (S : Set (Sequent Atom)) (I : Atom → Prop) : Sequent Atom → Prop
  | weakFull Δ c => (∀ x ∈ Δ, FullSupply (fullRecords S) I x) → FullSupply (fullRecords S) I c
  | strictFull Δ c => (∀ x ∈ Δ, FullSupply (fullRecords S) I x) → FullSupply (fullRecords S) I c
  | weakPartial _ _ => True
  | strictPartial _ _ => True

private theorem record_supply {S : Set (Sequent Atom)} {I : Atom → Prop} {Δ : Set Atom}
    {c : Atom} (hs : weakFull Δ c ∈ S ∨ strictFull Δ c ∈ S)
    (hΔ : ∀ x ∈ Δ, FullSupply (fullRecords S) I x) : FullSupply (fullRecords S) I c :=
  full_joint (h := fullRecords S) (Δ, c) hs (fun e he => by
    rcases he with he | he
    · exact hΔ e he
    · exact he.elim)

private theorem fullInv_of_derivable {S : Set (Sequent Atom)} (hc : Consistent S)
    (I : Atom → Prop) {s : Sequent Atom} (h : Derivable S s) : FullInv S I s := by
  induction h with
  | assumption member =>
    rename_i s
    cases s with
    | weakFull Δ c => exact fun hΔ => record_supply (Or.inl member) hΔ
    | strictFull Δ c => exact fun hΔ => record_supply (Or.inr member) hΔ
    | weakPartial _ _ => trivial
    | strictPartial _ _ => trivial
  | subsumptionStrictFull _ ih => exact ih
  | subsumptionStrictPartial _ _ => trivial
  | subsumptionStrictFullPartial _ _ _ => trivial
  | subsumptionWeakFullPartial _ _ _ => trivial
  | cut A Δ _ _ ihPremises ihCut =>
    intro hx
    apply ihCut
    rintro y ⟨i, rfl⟩
    exact ihPremises i (fun x hxi => hx x (Set.mem_iUnion.mpr ⟨i, hxi⟩))
  | transWeakWeak _ _ _ _ => trivial
  | transWeakStrict _ _ _ _ => trivial
  | transStrictWeak _ _ _ _ => trivial
  | identity a =>
    intro hx
    exact hx a rfl
  | nonCircularity _ self _ => exact False.elim (strictIrrefl hc _ self)
  | reverseSubsumption _ _ ih _ => exact ih

/-- A derivable weak full ground from `I`-inputs gives full supply from `I`
through the initial full records (PLG consistency excludes explosion). -/
theorem fullSupply_of_weakFull {S : Set (Sequent Atom)} (hc : Consistent S)
    (I : Atom → Prop) {Δ : Set Atom} {a : Atom} (hI : ∀ x ∈ Δ, I x)
    (hd : Derivable S (weakFull Δ a)) : FullSupply (fullRecords S) I a :=
  fullInv_of_derivable hc I hd (fun x hx => Supply.intrinsic x (hI x hx))

/-- Full supply from `I` through the initial full records gives a derivable
weak full ground of the same fact from `I`-inputs. Uses classical choice of
one derivation per member; consistency is not needed. -/
theorem weakFull_of_fullSupply {S : Set (Sequent Atom)} (I : Atom → Prop) {a : Atom}
    (hs : FullSupply (fullRecords S) I a) :
    ∃ Δ : Set Atom, (∀ x ∈ Δ, I x) ∧ Derivable S (weakFull Δ a) := by
  classical
  induction hs with
  | intrinsic e hi =>
    refine ⟨{e}, ?_, Derivable.identity e⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact hi
  | joint g hg _ ih =>
    choose Δf hleaf hder using ih
    let ι := {x // x ∈ g.1}
    have mem : ∀ i : ι, i.1 ∈ (allMembers (fullRecords S)).contributors g :=
      fun i => Or.inl i.2
    have outer : Derivable S (weakFull (Set.range (fun i : ι => i.1)) g.2) := by
      rw [Subtype.range_coe]
      rcases hg with h | h
      · exact Derivable.assumption h
      · exact Derivable.subsumptionStrictFull (Derivable.assumption h)
    refine ⟨⋃ i : ι, Δf i.1 (mem i), ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hleaf i.1 (mem i) x hi
    · exact Derivable.cut (fun i : ι => i.1) (fun i => Δf i.1 (mem i))
        (fun i => hder i.1 (mem i)) outer

/-- For a PLG-consistent presentation, a strict full ground of `a` from
`I`-inputs is derivable exactly when `a` has full supply through the initial
full records from the `I`-inputs that strictly ground `a`. -/
theorem strictFull_iff_fullSupply {S : Set (Sequent Atom)} (hc : Consistent S)
    (I : Atom → Prop) (a : Atom) :
    (∃ Δ : Set Atom, (∀ x ∈ Δ, I x) ∧ Derivable S (strictFull Δ a)) ↔
      FullSupply (fullRecords S) (StrictStop S I a) a := by
  constructor
  · rintro ⟨Δ, hI, hd⟩
    exact fullSupply_of_weakFull hc (StrictStop S I a)
      (fun x hx => ⟨hI x hx, Derivable.subsumptionStrictFullPartial hd hx⟩)
      (Derivable.subsumptionStrictFull hd)
  · intro hs
    obtain ⟨Δ, hleaf, hd⟩ := weakFull_of_fullSupply (StrictStop S I a) hs
    exact ⟨Δ, fun x hx => (hleaf x hx).1,
      Derivable.reverseSubsumption hd (fun x hx => (hleaf x hx).2)⟩

/-! ## The borrowed region of a fact -/

/-- Facts that `a` weakly partially grounds: they obtain at least partly in
virtue of `a`. -/
def BorrowedRegion (S : Set (Sequent Atom)) (a : Atom) : Set Atom :=
  {f | Derivable S (weakPartial a f)}

theorem mem_borrowedRegion_self (S : Set (Sequent Atom)) (a : Atom) :
    a ∈ BorrowedRegion S a :=
  Derivable.subsumptionWeakFullPartial (Derivable.identity a) rfl

/-- Each member of an initial full record weakly grounds its consequent. -/
theorem weakPartial_of_record {S : Set (Sequent Atom)} {g : Set Atom × Atom}
    (hg : (fullRecords S).admitted g) {u : Atom}
    (hu : u ∈ (allMembers (fullRecords S)).contributors g) :
    Derivable S (weakPartial u g.2) := by
  have hu' : u ∈ g.1 := by
    rcases hu with hu | hu
    · exact hu
    · exact hu.elim
  rcases hg with h | h
  · exact Derivable.subsumptionWeakFullPartial (Derivable.assumption h) hu'
  · exact Derivable.subsumptionStrictPartial
      (Derivable.subsumptionStrictFullPartial (Derivable.assumption h) hu')

theorem borrowedRegion_forwardClosed (S : Set (Sequent Atom)) (a : Atom) :
    ForwardClosed (allMembers (fullRecords S)) (BorrowedRegion S a) := by
  rintro g hg ⟨u, hu, hau⟩
  exact Derivable.transWeakWeak hau (weakPartial_of_record hg hu)

/-- In a consistent presentation no strict partial ground of `a` is in its
borrowed region (a strict ground with a weak return is a strict self-ground). -/
theorem strictStop_not_borrowed {S : Set (Sequent Atom)} (hc : Consistent S)
    (I : Atom → Prop) (a : Atom) :
    ∀ f ∈ BorrowedRegion S a, ¬ StrictStop S I a f := by
  intro f hf hstop
  exact strictIrrefl hc f (Derivable.transStrictWeak hstop.2 hf)

/-- No member of the borrowed region of `a` is supplied from strict
predecessors of `a` (filtered by `I`) by the initial full records that consume
no member of the region. -/
def NoIndependentEntry (S : Set (Sequent Atom)) (I : Atom → Prop) (a : Atom) : Prop :=
  NoEntry (allMembers (fullRecords S)) (StrictStop S I a) (BorrowedRegion S a)

/-- A borrowing trap on the region gives no independent entry: every initial
full record for a member of the region retains a member of the region. -/
theorem noIndependentEntryOfRetained {S : Set (Sequent Atom)} (hc : Consistent S)
    (I : Atom → Prop) (a : Atom)
    (hRetain : ∀ g, (fullRecords S).admitted g → g.2 ∈ BorrowedRegion S a →
      ∃ u ∈ g.1, u ∈ BorrowedRegion S a) :
    NoIndependentEntry S I a :=
  noEntryOfTrap _ _ _ ⟨strictStop_not_borrowed hc I a, fun g hg he => by
    obtain ⟨u, hu, huD⟩ := hRetain g hg he
    exact ⟨u, Or.inl hu, huD⟩⟩

/-- With no independent entry into its borrowed region, no strict full ground
of `a` from `I`-inputs is derivable from a consistent presentation. -/
theorem noStrictFullGroundOfNoEntry {S : Set (Sequent Atom)} (hc : Consistent S)
    (I : Atom → Prop) (a : Atom) (hNo : NoIndependentEntry S I a) :
    ¬ ∃ Δ : Set Atom, (∀ x ∈ Δ, I x) ∧ Derivable S (strictFull Δ a) := by
  intro hg
  exact noSupplyOfNoEntry _ _ _ hNo a (mem_borrowedRegion_self S a)
    ((strictFull_iff_fullSupply hc I a).mp hg)

/-- A finite path of supported record steps is a derivable weak partial ground. -/
theorem weakPartial_of_suppliedPath {S : Set (Sequent Atom)} {J : Atom → Prop}
    {d t : Atom} (hp : Relation.ReflTransGen (SuppliedStep (allMembers (fullRecords S)) J) d t) :
    Derivable S (weakPartial d t) := by
  induction hp with
  | refl => exact mem_borrowedRegion_self S d
  | tail _ step ih =>
    obtain ⟨g, hg, rfl, hu, _⟩ := step
    exact Derivable.transWeakWeak ih (weakPartial_of_record hg hu)

/-- A derivable strict full ground of `a` yields an independent entry `d` into
its borrowed region that is weakly equivalent to `a` (`a ≼ d` and `d ≼ a`).
Weak equivalence of fact labels is not numerical identity. -/
theorem entryOfStrictFull {S : Set (Sequent Atom)} (hc : Consistent S)
    (I : Atom → Prop) (a : Atom)
    (hg : ∃ Δ : Set Atom, (∀ x ∈ Δ, I x) ∧ Derivable S (strictFull Δ a)) :
    ∃ d, Entry (allMembers (fullRecords S)) (StrictStop S I a) (BorrowedRegion S a) d ∧
      Derivable S (weakPartial d a) := by
  obtain ⟨d, hd, hp⟩ := entryOfSupply _ _ _ (mem_borrowedRegion_self S a)
    ((strictFull_iff_fullSupply hc I a).mp hg)
  exact ⟨d, hd, weakPartial_of_suppliedPath hp⟩

/-! ## Route premises at a necessary self-edge (OPEN analyst bridges) -/

section Route

variable {W B O : Type}

/-- Every world's selected presentation of facts is PLG-consistent. A property
of the specified presentations, not an axiom about all actual explanation. -/
def PresentationsConsistent (S : W → Set (Sequent (Fact B O))) : Prop :=
  ∀ v, Consistent (S v)

/-- Borrowed strict input, strict half: at a self-edge of a concretum
necessary at `w`, at a world `v` where it exists, the selected supporting fact
`source v a` strictly partially grounds that concretum's positive existence
in the presentation at `v`. -/
def SelfEdgeSourceStrict (m : Profile W B) (w : W) (S : W → Set (Sequent (Fact B O)))
    (source : W → B → Fact B O) : Prop :=
  ∀ a v, m.concrete a → NecessaryAt m.ontic w a → m.ontic.ExistsAt v a →
    m.grounds v a a → StrictlyGrounds (S v) (source v a) (positive a)

/-- Borrowed strict input, return half: at such a self-edge, the concretum's
positive existence weakly partially grounds the supporting fact (the
supporting fact obtains at least partly in virtue of that existence). -/
def SelfEdgeSourceBorrows (m : Profile W B) (w : W) (S : W → Set (Sequent (Fact B O)))
    (source : W → B → Fact B O) : Prop :=
  ∀ a v, m.concrete a → NecessaryAt m.ontic w a → m.ontic.ExistsAt v a →
    m.grounds v a a → Derivable (S v) (weakPartial (positive a) (source v a))

/-- Complete-ground coverage: at such a self-edge, the presentation at `v`
derives a strict full ground of the concretum's positive existence whose
antecedents all satisfy the selected admissibility filter `I v`. -/
def SelfEdgeStrictFullGround (m : Profile W B) (w : W) (S : W → Set (Sequent (Fact B O)))
    (I : W → Fact B O → Prop) : Prop :=
  ∀ a v, m.concrete a → NecessaryAt m.ontic w a → m.ontic.ExistsAt v a →
    m.grounds v a a → ∃ Δ : Set (Fact B O), (∀ x ∈ Δ, I v x) ∧
      Derivable (S v) (strictFull Δ (positive a))

/-- Borrowing at the self-edge: the borrowed region of the concretum's
positive existence has no independent entry in the presentation at `v`. -/
def SelfEdgeNoIndependentEntry (m : Profile W B) (w : W)
    (S : W → Set (Sequent (Fact B O))) (I : W → Fact B O → Prop) : Prop :=
  ∀ a v, m.concrete a → NecessaryAt m.ontic w a → m.ontic.ExistsAt v a →
    m.grounds v a a → NoIndependentEntry (S v) (I v) (positive a)

end Route

/-! ## Matched controls (formal interpretations only) -/

namespace Control

/-- Fact labels: `a` the selected existence fact, `f` a nonborrowed
contributing fact, `b` a mode or joint requirement, `s` a strict predecessor,
`c` a second joint input. Labels only; no truth assignment is varied. -/
inductive Label where
  | a | f | b | c | s
  deriving DecidableEq

open Label

/-- Mixed self-enabling record: `{f, a} ≤ a` and `f ≺ a`. -/
def mixed : Set (Sequent Label) :=
  {x | x = weakFull {f, a} a ∨ x = strictPartial f a}

/-- The mixed record plus a target-free strict full ground `{f} < a`. -/
def mixedRepaired : Set (Sequent Label) :=
  {x | x = weakFull {f, a} a ∨ x = strictPartial f a ∨ x = strictFull {f} a}

/-- Indirect borrowing: `f ≺ a`, `{f, b} ≤ a`, `{a} ≤ b`. The only full record
for `a` omits `a`, but `b` borrows it. -/
def indirect : Set (Sequent Label) :=
  {x | x = strictPartial f a ∨ x = weakFull {f, b} a ∨ x = weakFull {a} b}

/-- The indirect presentation plus an independent full ground `{f} ≤ b`. -/
def indirectRepaired : Set (Sequent Label) :=
  {x | x = strictPartial f a ∨ x = weakFull {f, b} a ∨ x = weakFull {a} b ∨
    x = weakFull {f} b}

/-- Entry without supply: `s ≺ a`, `{s} ≤ b`, `{b, c} ≤ a`, `{a} ≤ b`,
`{a} ≤ c`. The fact `b` enters the borrowed region of `a` independently,
but `c` does not, so `a` still has no strict full ground. -/
def entryOnly : Set (Sequent Label) :=
  {x | x = strictPartial s a ∨ x = weakFull {s} b ∨ x = weakFull {b, c} a ∨
    x = weakFull {a} b ∨ x = weakFull {a} c}

/-- Everything is admissible. -/
def anyInput : Label → Prop := fun _ => True

/-- The matched controls:

* the mixed self-enabling record is consistent, but derives no full ground of
  `a` that omits `a` (so no strict full ground);
* adding `{f} < a` keeps it consistent with the self-enabling record present;
* the indirect presentation is consistent, its only initial full record for
  `a` omits `a`, yet `a` has no strict full ground, because the borrowed
  region has no independent entry;
* adding `{f} ≤ b` keeps it consistent and derives `{f} < a`;
* in the entry-only presentation (consistent) the borrowed region of `a` has
  an independent entry, yet `a` has no strict full ground. -/
def Controls : Prop :=
  (Consistent mixed ∧
    ¬ ∃ Δ : Set Label, a ∉ Δ ∧ Derivable mixed (weakFull Δ a)) ∧
  (Consistent mixedRepaired ∧ weakFull {f, a} a ∈ mixedRepaired ∧
    Derivable mixedRepaired (strictFull {f} a)) ∧
  (Consistent indirect ∧
    (∀ Δ, weakFull Δ a ∈ indirect → a ∉ Δ) ∧
    NoIndependentEntry indirect anyInput a ∧
    ¬ ∃ Δ : Set Label, Derivable indirect (strictFull Δ a)) ∧
  (Consistent indirectRepaired ∧ Derivable indirectRepaired (strictFull {f} a)) ∧
  (Consistent entryOnly ∧ ¬ NoIndependentEntry entryOnly anyInput a ∧
    ¬ ∃ Δ : Set Label, Derivable entryOnly (strictFull Δ a))

end Control

end TruthCore.Causality.BorrowedFullGround
