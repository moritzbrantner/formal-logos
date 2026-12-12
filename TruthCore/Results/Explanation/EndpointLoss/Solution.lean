module

public import TruthCore.Explanation.EndpointLoss
public import TruthCore.Results.Explanation.ExistenceDesignation.Solution

@[expose] public section
namespace TruthCore.Results.Explanation.EndpointLoss
open TruthCore.Causality.JointGroups (Groups)
open TruthCore.Causality.DerivativeJointPower (Supply)
open TruthCore.Explanation.PSRStrength
open TruthCore.Explanation.EndpointLoss
open TruthCore.Explanation.EndpointLoss.Example
open TruthCore.Explanation.ExistenceDesignation (tag tagged)

theorem identification : Identification := by
  intro F G h
  constructor
  · constructor
    · rintro ⟨R, fit⟩ g hg
      obtain ⟨p, hp, _⟩ := fit g hg
      exact ⟨p, hp⟩
    · intro all
      refine ⟨fun _ _ => True, fun g hg => ?_⟩
      obtain ⟨p, hp⟩ := all g hg
      exact ⟨p, hp, trivial⟩
  rintro ⟨R₀, initial⟩ u t ne
  constructor
  · intro hs R fit
    have reach : u = t ∨ Relation.TransGen R u t := by
      clear ne
      induction hs with
      | intrinsic _ hi => exact Or.inl hi.symm
      | joint g hg _ ih =>
        obtain ⟨p, hp, e⟩ := fit g hg
        rcases ih p hp with rfl | path
        · exact Or.inr (.single e)
        · exact Or.inr (path.tail e)
    exact reach.resolve_left ne
  · intro all
    let D := Supply h (· = u)
    let R := fun p q => D p → D q
    have fit : Fits h R := by
      intro g hg
      by_cases existsMissing : ∃ p ∈ h.contributors g, ¬ D p
      · obtain ⟨p, hp, hn⟩ := existsMissing
        exact ⟨p, hp, fun hd => (hn hd).elim⟩
      · have hd : D (h.effect g) := .joint g hg fun p hp =>
          Classical.byContradiction fun hn => existsMissing ⟨p, hp, hn⟩
        obtain ⟨p, hp, _⟩ := initial g hg
        exact ⟨p, hp, fun _ => hd⟩
    have path := all R fit
    clear ne all
    induction path with
    | single e => exact e (.intrinsic _ rfl)
    | tail _ e ih => exact e ih

theorem fromRecords : RecordTest := by
  rintro W B F G A w test candidate h actual retain audit ⟨v,t⟩ ⟨hv, ht, hw, lost⟩
  obtain ⟨g, hg, he, stable, inputs⟩ := audit v t hv ht hw
  have miss : ∃ p ∈ h.contributors g, ¬ A.holds v p := by
    by_contra all
    apply lost
    rw [← he]
    apply retain g hg v hv
    rintro e (hc | hen)
    · exact Classical.byContradiction fun hn => all ⟨e, hc, hn⟩
    · exact stable e hen
  obtain ⟨p, hp, hn⟩ := miss
  exact ⟨p, ⟨(inputs p hp).1, (actual g hg).2 p (.inl hp), hn⟩, (inputs p hp).2⟩

theorem endpoint : LocalTest := by
  intro W B F A w test candidate c y x h ne fit hs
  have paths := ((identification _ _ h).2 ⟨_, fit⟩ _ _ ne).mp hs
  have path := paths _ fit
  have varying : Fits h (fun p _ => Contingent A w p) := by
    intro g hg
    obtain ⟨p, hp, _⟩ := fit g hg
    exact ⟨p, hp, hp.2.1, g.1, hg.1, hp.2.2⟩
  obtain ⟨_, hc, _⟩ := Relation.TransGen.head'_iff.mp (paths _ varying)
  refine ⟨path, hc, ?_, ?_⟩
  · rintro z (rfl : z = x)
    exact ⟨y, path, Or.inr hc⟩
  · intro coh hn
    obtain ⟨v, hv, hl⟩ := hc.2
    exact hl ((coh v y).mpr (hn v hv))

private theorem population : TruthCore.Explanation.AbstractValueFoundation.BareValueFoundationAt
    value profile.concrete here ∧ TruthCore.Explanation.AbstractValueFoundation.ExclusiveRealization value := by
  refine ⟨⟨fun w => ⟨⟨w.1, rfl⟩, fun _ _ _ h => h⟩, ?_, ⟨true, trivial, rfl⟩, ?_⟩, ?_⟩
  · intro w x
    exact ⟨fun hx => ⟨true, hx, rfl⟩, fun ⟨a, ha, h⟩ => Eq.trans ha h⟩
  · exact fun _ _ hx => ⟨hx, (false, false), trivial, fun h => Bool.noConfusion h⟩
  · exact fun _ _ _ h k => Eq.trans (Eq.symm h) k

private theorem targetContingent (R) : Contingent (table R) here target :=
  ⟨rfl, (false, true), trivial, fun h => Bool.noConfusion h⟩

private theorem active : TruthCore.Explanation.ExistentialInheritance.ActualResources
    (table positive) here records := by
  intro g _
  cases g <;> constructor <;> first | rfl | (rintro p (hp | hn); subst p; rfl; exact hn.elim)

private theorem sufficient : TruthCore.Explanation.ExistentialInheritance.RulesPreserveTruth
    (table positive) here records := by
  intro g _ v _ mem
  cases g
  · exact mem middle (Or.inl rfl)
  · exact mem donor (Or.inl rfl)

private theorem positiveFit (k) : Fits (observations k) ((table positive).explains here) := by
  apply fromRecords _ _ _ _ _ _ _ _ records active sufficient
  rintro v t _ ⟨_, rfl | rfl⟩ _
  · refine ⟨true, trivial, rfl, fun _ h => h.elim, ?_⟩
    rintro p (rfl : p = donor)
    exact ⟨.inl ⟨rfl, .inl rfl⟩, rfl, .inl ⟨rfl, rfl⟩⟩
  · refine ⟨false, trivial, rfl, fun _ h => h.elim, ?_⟩
    rintro p (rfl : p = middle)
    exact ⟨.inr ⟨rfl, .inl rfl⟩, rfl, .inr ⟨rfl, rfl⟩⟩

private theorem selected : Fits (observations false) ((table selection).explains here) := by
  rintro ⟨v,t⟩ ⟨_, h, _, _⟩
  change trial false v t at h
  rcases h with ⟨rfl, rfl | rfl⟩
  · exact ⟨condition, ⟨.inl ⟨rfl, .inr rfl⟩, rfl, fun h => Bool.noConfusion h⟩,
      rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨middle, ⟨.inr ⟨rfl, .inl rfl⟩, rfl, fun h => Bool.noConfusion h⟩,
      rfl, .inr ⟨rfl, .inl rfl⟩⟩

private theorem blocked : ¬ TruthCore.Explanation.AncestryEvidence.Covered
    (table selection) here profile.concrete {false} := by
  intro hc
  obtain ⟨y, hp, _⟩ := hc false rfl
  obtain ⟨_, ⟨_, edge⟩, _⟩ := Relation.TransGen.head'_iff.mp hp
  rcases edge with ⟨he,_⟩ | ⟨he,_⟩ <;> cases he

private theorem tracePath : traced true := by
  have mid : Supply (observations true) (· = donor) middle := by
    refine .joint ((false,true), middle)
      ⟨trivial, ⟨rfl, .inl rfl⟩, rfl, fun h => Bool.noConfusion h⟩ ?_
    rintro p ⟨hp, _, lost⟩
    change candidates p middle at hp
    rcases hp with ⟨_, hd | rfl⟩ | ⟨he, _⟩
    · exact .intrinsic p hd
    · exact (lost rfl).elim
    · cases he
  refine Supply.joint ((false,true), target)
    ⟨trivial, ⟨rfl, .inr rfl⟩, rfl, fun h => Bool.noConfusion h⟩ ?_
  rintro p ⟨hp, _, lost⟩
  change candidates p target at hp
  rcases hp with ⟨he,_⟩ | ⟨_, rfl | rfl⟩
  · cases he
  · exact mid
  · exact (lost rfl).elim

private theorem covered (k) (R) (fit : Fits (observations k) ((table R).explains here))
    (trace : traced k) :
    TruthCore.Explanation.AncestryEvidence.Covered (table R) here profile.concrete {false} :=
  (endpoint _ _ _ (table R) here (trial k) candidates profile.concrete true false
    (fun h => by cases h) fit trace).2.2.1

theorem controls : Controls := by
  refine ⟨population.1, population.2, ?_, active, sufficient, ?_, blocked, ?_,
    covered true positive (positiveFit true) tracePath, ?_⟩
  · intro R
    exact ⟨ExistenceDesignation.taggedCoherent _ _ _, rfl, targetContingent R, fun _ => rfl⟩
  · refine ⟨⟨targetContingent brute, ?_⟩, ?_⟩
    · rintro ⟨r, _, _, h | h⟩ <;> cases h
    · rintro x ⟨ne,_⟩
      cases x
      · exact (ne rfl).elim
      · exact ⟨false, .single ⟨rfl, rfl, .inl rfl⟩, .inl trivial⟩
  · intro k
    refine ⟨positiveFit k, ?_, ?_, ?_⟩
    · intro fit
      obtain ⟨_, _, _, _, h | h⟩ := fit ((false,k), target)
        ⟨trivial, ⟨rfl, .inr rfl⟩, rfl, fun h => Bool.noConfusion h⟩
      all_goals cases h
    · constructor
      · intro fit
        cases k
        · rfl
        · exact (blocked (covered true selection fit tracePath)).elim
      · rintro rfl
        exact selected
    · constructor
      · intro ht
        cases k
        · exact (blocked (covered false selection selected ht)).elim
        · rfl
      · rintro rfl
        exact tracePath
  · intro hc
    obtain ⟨y, hp, _⟩ := hc true rfl
    cases hp with
    | single e | tail _ e => rcases e with ⟨_, ⟨_,h⟩ | ⟨_,h⟩⟩ <;> cases h

end TruthCore.Results.Explanation.EndpointLoss
