module

public import TruthCore.English.VanRoojen.MoralCognitivism
public import TruthCore.English.OConnor.Metaethics
public import TruthCore.Metaethics.ErrorSenses

@[expose] public section

namespace TruthCore.Results.Comparison.MoralError.MoralErrorSenses
open TruthCore.English.VanRoojen
open TruthCore.English.OConnor
open TruthCore.Metaethics

/-- Q-MORAL-ERROR, robust reading (#1558): error taken over robust truth-aptness. Since
quasi-realism makes no moral sentence robustly truth-apt, no one errs robustly about a
moral matter. The minimal aptness the reading also grants is not used. -/
theorem quasiRealismExcludesRobustMoralError {Agent Sentence : Type}
    (Accepts : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt Holds : Sentence → Prop)
    (hQuasiRealism : QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt) :
    NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  intro x φ hMoral hErrs
  -- an error over robust aptness is about a robustly truth-apt sentence
  have hRobust : RobustlyTruthApt φ := hErrs.2.1
  -- quasi-realism denies every moral sentence robust aptness
  exact (hQuasiRealism φ hMoral).2 hRobust

/-- Q-MORAL-DISAGREEMENT, robust reading (#1558): no two people genuinely contradict each
other about a moral sentence when contradiction is taken over robust truth-aptness. -/
theorem quasiRealismExcludesRobustGenuineContradiction {Agent Sentence : Type}
    (Accepts Rejects : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt : Sentence → Prop)
    (hQuasiRealism : QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt) :
    NoRobustGenuineMoralContradiction Accepts Rejects Moral RobustlyTruthApt := by
  intro x y φ hMoral hContradict
  have hRobust : RobustlyTruthApt φ := hContradict.2.2
  exact (hQuasiRealism φ hMoral).2 hRobust

/-- Re-presentation probe for the error result (#2190): with the minimal predicate
existentially closed, the premise holds exactly when the conclusion holds for every
acceptance and truth assignment. Acceptance and truth are not free selectors (the world
fixes them), and at fixed acceptance and truth the conclusion is strictly weaker than the
premise: a robustly apt moral sentence that no one wrongly accepts satisfies the
conclusion and falsifies the premise. So the result does not restate its conclusion; its
content is the definition of error applied to the robust predicate, as in
EMOTIVISM-EXCLUDES-MORAL-ERROR. -/
theorem errorProbe {Sentence : Type} (Moral RobustlyTruthApt : Sentence → Prop) :
    (∃ TruthApt : Sentence → Prop,
        QuasiRealistMinimalTruthAptReading Moral TruthApt RobustlyTruthApt) ↔
      ∀ (Agent : Type) (Accepts : Agent → Sentence → Prop) (Holds : Sentence → Prop),
        NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  constructor
  · rintro ⟨TruthApt, h⟩ Agent Accepts Holds
    exact quasiRealismExcludesRobustMoralError Accepts Moral TruthApt RobustlyTruthApt Holds h
  · intro h
    refine ⟨fun _ => True, fun φ hMoral => ⟨trivial, fun hRobust => ?_⟩⟩
    exact h Unit (fun _ _ => True) (fun _ => False) () φ hMoral ⟨trivial, hRobust, id⟩

/-- The robust and minimal error questions come apart (premise-free control, #1558):
one quasi-realist interpretation (one person and one moral sentence, minimally but not
robustly truth-apt, not true, accepted; the model of QUASI-REALISM-ADMITS-MORAL-ERROR)
has no robust error and has a minimal one. -/
theorem robustExclusionMissesMinimalError : RobustExclusionMissesMinimalError :=
  ⟨fun _ _ => True, fun _ => True, fun _ => True, fun _ => False, fun _ => False,
    fun _ _ => ⟨trivial, id⟩,
    quasiRealismExcludesRobustMoralError _ _ _ _ _ (fun _ _ => ⟨trivial, id⟩),
    ⟨(), (), trivial, trivial, trivial, id⟩⟩

/-- Q-MORAL-ERROR, robust reading, O'Connor's column (#1558): his emotivism denies every
moral sentence aptitude for truth (TRUTH_APT_1); with the open bridge that robust aptness
is a kind of aptitude, no moral sentence is robustly truth-apt, so no one errs robustly
about a moral matter. -/
theorem emotivismExcludesRobustMoralError {Agent Sentence : Type}
    (Accepts : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt Holds : Sentence → Prop)
    (hEmotivism : MoralStatementsLackTruthValueReading Moral TruthApt)
    (hBridge : RobustAptnessIsAptitude RobustlyTruthApt TruthApt) :
    NoRobustMoralError Accepts Moral RobustlyTruthApt Holds := by
  intro x φ hMoral hErrs
  -- an error over robust aptness is about a robustly truth-apt sentence
  have hRobust : RobustlyTruthApt φ := hErrs.2.1
  -- the bridge: a robustly truth-apt sentence is apt for truth; emotivism denies that
  exact hEmotivism φ hMoral (hBridge φ hRobust)

/-- Q-MORAL-DISAGREEMENT, robust reading, O'Connor's column (#1558). -/
theorem emotivismExcludesRobustGenuineContradiction {Agent Sentence : Type}
    (Accepts Rejects : Agent → Sentence → Prop) (Moral TruthApt RobustlyTruthApt : Sentence → Prop)
    (hEmotivism : MoralStatementsLackTruthValueReading Moral TruthApt)
    (hBridge : RobustAptnessIsAptitude RobustlyTruthApt TruthApt) :
    NoRobustGenuineMoralContradiction Accepts Rejects Moral RobustlyTruthApt := by
  intro x y φ hMoral hContradict
  exact hEmotivism φ hMoral (hBridge φ hContradict.2.2)

/-- Omission control for the bridge (non-triviality, #1376): without it, a moral sentence
can lack O'Connor's aptitude and still be robustly truth-apt, and then an accepted, untrue
one is a robust error. So the robust exclusion does not follow from emotivism alone. -/
theorem bridgeOmissionControl :
    ∃ (Accepts : Unit → Unit → Prop) (Moral TruthApt RobustlyTruthApt Holds : Unit → Prop),
      MoralStatementsLackTruthValueReading Moral TruthApt ∧
        ¬ RobustAptnessIsAptitude RobustlyTruthApt TruthApt ∧
        ¬ NoRobustMoralError Accepts Moral RobustlyTruthApt Holds :=
  ⟨fun _ _ => True, fun _ => True, fun _ => False, fun _ => True, fun _ => False,
    fun _ _ h => h,
    fun h => h () trivial,
    fun h => h () () trivial ⟨trivial, trivial, id⟩⟩

end TruthCore.Results.Comparison.MoralError.MoralErrorSenses
