# Carrier senses: classification for #2242 (slice 1)

Issue #2242 asks which active senses whose `lean_declaration` is a structure, class or inductive type name a dictionary or carrier type rather than a meaning of their term. #2212 keeps the definitional-inclusion checker conservative: a sense stated only as the type of a bound variable counts as a direct use. A pure carrier sense therefore makes every statement over it "mix" with the meanings stated over it. The fix is a governed `not_a_meaning` retirement ([decision](../decisions/2026-11-28-01-retired-senses.md); [corpus model](../corpus-model.md), "Retired senses"), not a looser checker.

## Method

Each candidate of the issue's table was read against its definition record, its disambiguation's resolution, its Lean declaration and doc comment, and its uses (statements, sense bridges, `term_senses`, specs). Names were not evidence. Three classes:

- **(i) meaning.** A statement can assert or deny it, or the term contrasts it with a sibling. This includes Prop-valued structures and inductive predicates (`type_former` false in `corpus/definition-status.json`), and structures whose fields carry the contrasted meaning: those are meanings mis-pointed at their structure and should be re-pointed to the field, not retired.
- **(ii) carrier.** A type that only parameterises other senses, which no statement asserts or contrasts with a sibling. Retired as `not_a_meaning` with reference #2242.
- **(iii) unclear.** Left active and listed with the open question.

When in doubt the class is (i) or (iii). A retirement acts like an exemption from the mixing rule, so each is listed with the arguments it would mix if active (`truth senses ratchet --base`), and each of those arguments states the carrier only as the type of the frame or table its statements range over.

`truth check` now confirms mechanically that a `not_a_meaning` retirement names a Type-valued structure, class or inductive (`type_former` from `scripts/DefinitionStatus.lean`, read offline). A refuting entry fails `truth check`; a missing or stale entry warns there and fails `truth senses ratchet --base` for a retirement new since the base. That is necessary, not sufficient: the (iii) rows below are Type-valued but not retired.

## Results

Counts: 118 senses on 75 declarations: (i) meaning 81, (ii) carrier, retired 7, (iii) unclear 30.

The "allowlist entries" column counts the entries of `corpus/sense-index-allowlist.json` at the base (a320ec4bd) that name the sense.

| Sense | Declaration | Kind | Class | Allowlist entries | Evidence |
| --- | --- | --- | --- | --- | --- |
| POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_7 | `Causality.CausalConcreteRivalBoundary.Frame` | structure | ii, retired | 16 | Module doc: "thinner interface" reusing the Ontic and esse vocabulary; statements apply OwnerCommitmentAt (_4) to its fields, never contrast the frame with it. |
| RECEPTION_OF_ESSE_VERSUS_EXTERNAL_CAUSE_3 | `Causality.EsseReceptionDefinitionFork.Frame` | structure | ii, retired | 13 | DEF: "analyst state-indexed interface"; Unites, Communicates, Received are independent fields; same pattern as the #1376 definition-fork Frame. |
| CAN_DUTY_RETENTION_ACTION_IDENTITY_1 | `Modal.RetainedDuty.Case` | structure | ii, retired | 9 | DEF: one agent with four independent stipulated Stage → Action → Prop fields; PresentOIC, Ought, Plan are the meanings stated over it. |
| EVIL_DISAPPROVAL_AND_INTERNAL_OBJECTION_1 | `Metaethics.EvilObjection.Critic` | structure | ii, retired | 5 | Doc: an interpreted critic's utterances whose role names "do not fix their truth values or moral classification". |
| PROVABLE_AND_THEOLOGICAL_PROOF_STANDARD_1 | `Logic.ScopedEmpiricalProofBarrier.Inquiries` | structure | ii, retired | 5 | DEF: "an inquiry table fixes a carrier of presentations"; the subject, premise and method definitions are stated over it. |
| DOING_OTHERWISE_LAWFULNESS_AND_ABSENCE_1 | `Modal.ChoiceContext.History` | structure | ii, retired | 2 | DEF: History "separately stores" Boolean law selector, preference and constraint; Alternative, Unconstrained, relationalLaw are the meanings. |
| AVERAGE_WELFARE_TOTAL_WELFARE_AND_MORALLY_1 | `Ethics.PopulationAggregation.Profile` | structure | ii, retired | 1 | DEF: stipulated population summary (count, mean); TotalRanking and AverageRanking are the compared meanings. |
| NECESSARY_11 | `Modal.Frame` | structure | ii, retired (slice 2) | 188 | Split first: the box meaning that specs, paraphrases and the schema bridges used is the new sense NECESSARY_17 (`Modal.FrameBox.FrameNecessaryAt`); the four route schema statements and the schema-strictness control link it. The other links are frame vocabulary (worlds and accessibility). |
| WORLD_RELATIVE_EXISTENCE_METAPHYSICAL_ESSE_NECESSITY_1 | `German.Kant.CosmologicalInference.Ontic` | structure | iii | 33 | Resolution names "world-relative candidate existence (DEF-KANT-ONTOLOGICAL-MODEL)" as a sense and flags the live ExistsAt-versus-esse fork; the meaning is the ExistsAt field. Re-point, do not retire. |
| MAXIMAL_IN_A_SELECTED_PERFECTION_GREATEST_5 | `Causality.MaximumDefinitionFork.Frame` | structure | iii | 11 | A carrier by its resolution ("bridge vocabulary relating the senses, not a reading"), but its record maxime-ens.json is in a reviewed root-route bundle audit (scripts/bundle_audit.py) and an argument bridges Frame to MAXIME through statement c323e046; retirement needs the audit re-reviewed and that bridge rerouted. Would narrow 11 entries. |
| POSSIBLE_UNIVERSAL_CAUSATION_ACTUAL_EXERCISE_1 | `German.Kant.CosmologicalInference.Ontic` | structure | iii | 10 | Same Ontic model; its Causes field may be the intended sense of possible causation. |
| JOINT_CAUSE_VERSUS_MEMBERSHIP_EDGE_EXERCISE_1 | `Causality.JointGroups.Groups` | structure | iii | 8 | A carrier by its DEF ("Groups is a container of contributor and enabling-condition event sets"; its arguments call it the "joint-record dictionary"), but the record has only one other sense (suffices): retiring it would leave a one-sense disambiguation, which truth check rejects, and four arguments declare it in term_senses. The record would have to be dissolved or re-forked, which the retirement governance does not cover. |
| UNITING_CAUSE_VERSUS_EFFICIENT_CAUSE_4 | `Causality.ComposerTemporalDefinitionFork.Frame` | structure | iii | 5 | Frame carries EfficientAt (efficient activity at a time), a candidate reading of efficient cause. |
| ONTIC_GROUNDING_LOCAL_LAW_SATISFACTION_PREDICTIVE_2 | `Epistemology.UltimateExplanation.Profile` | structure | iii | 4 | Same Profile; the term lists local law satisfaction as a reading. |
| REASON_CUSTOM_PRACTICAL_RELIANCE_AND_EPISTEMIC_3 | `Modern.Hume.Induction.Verdict` | inductive | iii | 4 | Verdict (entitled, withheld, unsettled): values may be the epistemic readings. |
| REASON_CUSTOM_PRACTICAL_RELIANCE_AND_EPISTEMIC_4 | `Modern.Hume.Induction.Assessment` | structure | iii | 4 | Same Assessment. |
| SAME_ACT_DETERMINISTIC_RESPONSE_AND_NECESSARY_1 | `Modal.SelectedEffectBridge.OutputProfile` | structure | iii | 4 | DEF reads as a carrier ("act-output overlay"), but argument 0e335f77 routes four sense_bridges (_2.._5 → _1) through it; retirement needs those bridges reworked first. |
| ONTIC_GROUNDING_LOCAL_LAW_SATISFACTION_PREDICTIVE_6 | `Modern.Hume.Induction.Assessment` | structure | iii | 3 | Assessment records reliance, foundation and verdict: possibly the normative-entitlement reading. |
| REPORTED_MESSIANIC_EXALTATION_DIVINE_AUTHORITY_3 | `Case.Catholicism.Signature` | structure | iii | 3 | DEF-SKELETON-OPEN-PREDICATES: the meanings are Signature fields; the sense is mis-pointed at the structure (lane B). |
| DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_1 | `Logic.Regress.Graph` | structure | iii | 2 | Resolution: "Graph dependence records only directed structure", i.e. a structural reading of dependence. |
| REASON_OR_CAUSE_OF_EXISTENCE_1 | `Explanation.ExistencePSR.Reason` | inductive | iii | 2 | Reason (intrinsic or circumstance) classifies candidate reasons; may be the meaning of "reason". |
| SHARED_GROUP_RECORD_FOR_FACT_GROUNDS_2 | `Causality.JointGroups.Groups` | structure | iii | 2 | Same container as JOINT_CAUSE_1, but this term names the shared group record itself. |
| WHY_THIS_COMPLETE_HISTORY_DIAGONAL_RIGID_1 | `Explanation.ActualWorldGap.Case` | structure | iii | 2 | Case defines the rigid total-history fact, one of the readings the term lists. |
| DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_6 | `Explanation.ExistencePSR.Reason` | inductive | iii | 1 | Same Reason type. |
| ETERNITY_AND_STABLE_DURATION_5 | `Causality.EternityDefinitionFork.Frame` | structure | iii | 1 | Frame carries an independent primitive Eternal, a candidate meaning of eternity. |
| FORGIVENESS_AUTHORITY_AS_REPORTED_OR_HISTORICALLY_2 | `Case.Catholicism.Signature` | structure | iii | 1 | As above (Signature fields; lane B). |
| IF_THE_NORMALLY_NECESSARY_PUBLIC_CONTRIBUTOR_1 | `Modal.CounterpossibleConservativity.State` | inductive | iii | 1 | State distinguishes normal from repair contexts, possibly the counterpossible reading itself. |
| POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_3 | `Causality.CausalPowerConcreteness.IntendedProfile` | structure | iii | 1 | Profile that builds in the required causal interpretation ("the weaker #1094 contract"): arguably an interpretation, not only a dictionary. |
| RELATIVE_EXPRESSIVE_MEMBERSHIP_PRAGMATIC_ADOPTION_4 | `Logic.Verificationism.Language` | structure | iii | 1 | Language may carry the ambient-truth reading of the term. |
| REPEATABLE_FEATURE_ORIGIN_VERSUS_INDIVIDUAL_ACCIDENT_1 | `Causality.AccidentalFeatureOrigin.RoleSchema` | structure | iii | 1 | RoleSchema fixes Feature as a repeatable kind, which is the term's first reading. |
| SAME_SHIP_1 | `Mereology.TheseusIdentity.Stage` | inductive | iii | 1 | Stage distinguishes occurrence from numerical bearer; may be the reading. |
| FORM_EQUALITY_EXALTATION_AND_ATTRIBUTION_2 | `Case.Catholicism.Signature` | structure | iii | 0 | As above (Signature fields; lane B). |
| GROUNDING_COMPLETE_GROUNDS_REASON_PROJECTION_1 | `Explanation.GroundingBaseline.Extension` | structure | iii | 0 | Extension adds independent world-indexed grounds, a candidate meaning of grounding. |
| I_AM_SPEECH_FORM_CONTEXTUAL_INTERPRETATION_2 | `Case.Catholicism.Signature` | structure | iii | 0 | As above (Signature fields; lane B). |
| LAW_CONSISTENCY_CONDITIONAL_UNIQUENESS_REPRESENTED_REALIZATION_2 | `Epistemology.UltimateExplanation.Profile` | structure | iii | 0 | Profile is the local law (allowed-successor relation); "local law" readings are listed in the term. |
| POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_5 | `Causality.CausalPowerConcreteness.EsseIntendedProfile` | structure | iii | 0 | Esse-extended intended profile; same question as _3. |
| RESPECT_2 | `Causality.NecessarySimplePlurality.Respect` | inductive | iii | 0 | "The respect type of a constructed finite model": carrier-like, but linked by no mixing; nothing to gain. |
| INTRINSIC_PRODUCTIVE_CONTRIBUTION_VERSUS_SOURCE_BACKED_1 | `Causality.DerivativeJointPower.Supply` | inductive, Prop | i | 51 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| POTENCY_CAPACITY_AND_POWER_ACROSS_ADOPTED_2 | `Latin.Aquinas.SummaTheologiae.MotionModel` | structure | i | 25 | DEF-INDEPENDENT-POTENCY, "independently supplied potency predicate", contrasted with adopted POTENCY_1 in the resolution (field InPotency). |
| SEPARATION_1 | `Greek.Plato.Forms.Vocabulary` | structure | i | 17 | Meaning carried by a field: the DEF defines the field predicate (Independent), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| CAUSE_5 | `Greek.Plato.Forms.Vocabulary` | structure | i | 12 | Meaning carried by a field: the DEF defines the field predicate (Explains), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| THEOLOGY_VERSUS_GRAMMAR_OF_A_RELIGIOUS_1 | `Alternatives.ConciliarGrammarDefinitions.RoleProfile` | structure | i | 11 | RoleProfile.Theological is the theology side of the term's contrast. |
| FOUNDED_BY_GOD_THROUGH_AN_ENVOY_1 | `Case.Catholicism.StageThree.DivineFounding.Agency` | structure | i | 10 | Agency fields state founding through an envoy; the meaning of the term. |
| RECOGNIZABLE_REVELATION_1 | `Alternatives.RevelationRecognition.RecognitionProfile` | structure | i | 10 | Recognition capability, contrasted with actual recognition _2. |
| FORM_3 | `Greek.Plato.Forms.Vocabulary` | structure | i | 9 | Meaning carried by a field: the DEF defines the field predicate (FormOf), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| IS_F_1 | `Greek.Plato.Forms.Vocabulary` | structure | i | 9 | Meaning carried by a field: the DEF defines the field predicate (Exemplifies), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| IS_F_2 | `Greek.Plato.Forms.Vocabulary` | structure | i | 9 | Meaning carried by a field: the DEF defines the field predicate (Essentially), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| LIKENESS_1 | `Greek.Plato.Forms.Vocabulary` | structure | i | 9 | Meaning carried by a field: the DEF defines the field predicate (Like), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| LIKENESS_2 | `Greek.Plato.Forms.Vocabulary` | structure | i | 9 | Meaning carried by a field: the DEF defines the field predicate (Imitates), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| PARTICIPATION_1 | `Greek.Plato.Forms.Vocabulary` | structure | i | 9 | Meaning carried by a field: the DEF defines the field predicate (Participates), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| PARTICIPATION_2 | `Greek.Plato.Forms.Vocabulary` | structure | i | 9 | Meaning carried by a field: the DEF defines the field predicate (ModelFor, Imitates), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| PRODUCTIVE_CONTRIBUTION_VERSUS_ENABLING_OCCURRENCE_EXISTENTIAL_1 | `Causality.DerivativeJointPower.Supply` | inductive, Prop | i | 9 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| EVIDENCE_IN_THE_RESURRECTION_PILOT_2 | `History.Resurrection.State` | structure | i | 8 | Historical finding, contrasted with reported evidence _1 (lane B). |
| MEANINGFUL_3 | `Logic.Verificationism.Language` | structure | i | 8 | The term lists "truth conditions" as a reading; Language is that reading (the #2212 reviewer's warning). |
| EXPLANATION_1 | `Greek.Plato.Forms.Vocabulary` | structure | i | 7 | Meaning carried by a field: the DEF defines the field predicate (Explains), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| FIXED_AGENT_WORLD_INDEXED_K_1 | `Logic.FitchKnowability.Context` | structure | i | 6 | Context.K is the fixed-agent world-indexed K the term contrasts with distributed knowledge (_2, _3). |
| LEAST_GRAPH_FOUNDATION_SUPPLIED_CONTRIBUTION_INTRINSIC_2 | `Causality.DerivativeJointPower.Supply` | inductive, Prop | i | 6 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| NAMES_2 | `Modern.Russell.Existence.StrictNameAt` | structure | i | 5 | Strict name at a world (referent and denotation): a reading of "name". |
| ANSWERING_A_CONTRAST_STOPPING_4 | `Explanation.ExplanatoryAdequacy.ReasonClosed` | structure, Prop | i | 4 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| EXPLANATION_6 | `Greek.Plato.ParticipationGrounding.Explanation` | structure | i | 4 | Meaning carried by a field: the DEF defines the field predicate (Produces), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| EXPLANATION_7 | `Greek.Plato.ParticipationGrounding.Explanation` | structure | i | 4 | Meaning carried by a field: the DEF defines the field predicate (Identifies), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| MENTAL_REPRESENTATION_1 | `Alternatives.MindPhysicalism.Frame` | structure | i | 4 | Occurrence-kind reading of mental representation, contrasted with the content reading _2. |
| MENTAL_REPRESENTATION_2 | `Alternatives.Intentionality943.Semantics` | structure | i | 4 | Content-semantics reading, contrasted with _1. |
| TRUE_1 | `Logic.SelfApplication.TruthSemantics` | structure | i | 4 | Meaning carried by a field: the DEF defines the field predicate (trueAbs), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| WHAT_A_JUDGMENT_REPORTS_1 | `Alternatives.Intentionality943.Semantics` | structure | i | 4 | Content reading, contrasted with the self-affection report _2. |
| EXPLANATION_2 | `Greek.Plato.Parmenides.ParticipationChallenges.Explanation` | structure | i | 3 | Meaning carried by a field: the DEF defines the field predicate (Ground), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| EXPLANATION_3 | `Greek.Plato.Parmenides.ParticipationChallenges.Explanation` | structure | i | 3 | Meaning carried by a field: the DEF defines the field predicate (ProducesChange), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| KNOWLEDGE_1 | `Greek.Plato.Parmenides.ParticipationChallenges.Cognition` | structure | i | 3 | Meaning carried by a field: the DEF defines the field predicate (Knows), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| KNOWLEDGE_2 | `Greek.Plato.Parmenides.ParticipationChallenges.Cognition` | structure | i | 3 | Meaning carried by a field: the DEF defines the field predicate (Direct), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| NATURE_IN_THE_KNOWER_CONSTITUTION_1 | `Latin.Aquinas.SummaTheologiae.HumanIntellect.Model` | structure | i | 3 | Meaning carried by a field: the DEF defines the field predicate (IsBody, HasNaturally: the constitution reading), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| SEPARATION_2 | `Greek.Plato.Parmenides.ParticipationChallenges.Explanation` | structure | i | 3 | Meaning carried by a field: the DEF defines the field predicate (Inheres), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| SEPARATION_3 | `Greek.Plato.Parmenides.ParticipationChallenges.Cognition` | structure | i | 3 | Meaning carried by a field: the DEF defines the field predicate (IntelligibleAgent), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| CAUSE_3 | `Causality.AristotelianCauseModes.FourCauseModes` | structure | i | 2 | Aristotle's four modes of cause: a reading of cause. |
| COMPONENT_CUT_AND_FOUNDATION_VERSUS_JOINT_3 | `Causality.DerivativeJointPower.Supply` | inductive, Prop | i | 2 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| PERSONAL_CHOICE_IMPERSONAL_GROUND_1 | `Explanation.ExplanatorySymmetry.Marks` | structure, Prop | i | 2 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| PRESENCE_1 | `Greek.Plato.Parmenides.ParticipationChallenges.Mereology` | structure | i | 2 | Meaning carried by a field: the DEF defines the field predicate (WholeAt), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| PRESENCE_2 | `Greek.Plato.Parmenides.ParticipationChallenges.Mereology` | structure | i | 2 | Meaning carried by a field: the DEF defines the field predicate (Allocated), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| PRESENCE_3 | `Greek.Plato.Forms.Vocabulary` | structure | i | 2 | Meaning carried by a field: the DEF defines the field predicate (Participates), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| REPORTED_MESSIANIC_EXALTATION_DIVINE_AUTHORITY_1 | `Greek.NewTestament.Mark.HighPriestAnswer.Narrative` | structure | i | 2 | Reported titles and prediction: the as-reported reading (lane B). |
| BODILY_INVOLVEMENT_IN_AN_INTELLECTUAL_EXERCISE_2 | `Latin.Aquinas.SummaTheologiae.HumanIntellect.OperationAttribution` | structure | i | 1 | Meaning carried by a field: the DEF defines the field predicate (BodyShares: the bodily-sharing reading), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| CAN_DUTY_RETENTION_ACTION_IDENTITY_4 | `Modal.RetainedDuty.Plan` | structure | i | 1 | Branching future ability (BranchAbility, FeasibleAbility): a reading of "can". |
| CAUSAL_CAPACITY_VERSUS_ACTUAL_EXERCISE_4 | `Causality.FinitelyGroundedPower` | inductive, Prop | i | 1 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| CLOSURE_3 | `Explanation.ExplanatoryAdequacy.ReasonClosed` | structure, Prop | i | 1 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_3 | `Logic.RegressDomains.GeneratedWarrant` | inductive, Prop | i | 1 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| ESSENTIAL_CAUSAL_DEPENDENCE_LOCAL_TRANSMISSION_3 | `Causality.FinitelyGroundedPower` | inductive, Prop | i | 1 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| EVIDENCE_SUPPORT_VERSUS_WORLDVIEW_TRUTH_1 | `Logic.ContrastiveWorldview.Comparison` | structure | i | 1 | Contrastive Bayesian comparison: the evidence-support side. |
| EVIDENCE_SUPPORT_VERSUS_WORLDVIEW_TRUTH_2 | `Logic.ContrastiveWorldview.Case` | structure | i | 1 | Case.trueHypothesis is the worldview-truth side of the contrast. |
| FORGIVENESS_AUTHORITY_AS_REPORTED_OR_HISTORICALLY_1 | `Greek.NewTestament.Mark.ForgivenessAuthority.Narrative` | structure | i | 1 | Reported attribution: the as-reported reading (lane B). |
| INSTRUMENT_MOVED_MOVER_AND_SECONDARY_CAUSE_3 | `Causality.DerivativeJointPower.Supply` | inductive, Prop | i | 1 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| MAN_HUMAN_1 | `Greek.Plato.Forms.Vocabulary` | structure | i | 1 | Meaning carried by a field: the DEF defines the field predicate (human individual), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| NO_ORGAN_VERSUS_OPERATION_2 | `Latin.Aquinas.SummaTheologiae.HumanIntellect.OperationAttribution` | structure | i | 1 | Meaning carried by a field: the DEF defines the field predicate (IntellectualExercise, BodyShares), so the sense is a meaning mis-pointed at the structure; re-point to the projection, do not retire. |
| PRODUCTIVE_CONTRIBUTION_VERSUS_ENABLING_OCCURRENCE_EXISTENTIAL_2 | `Causality.FinitelyGroundedPower` | inductive, Prop | i | 1 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| REPORTED_MESSIANIC_EXALTATION_DIVINE_AUTHORITY_2 | `Greek.NewTestament.Mark.ForgivenessAuthority.Narrative` | structure | i | 1 | Reported attribution: the as-reported reading (lane B). |
| UNDERIVED_POWER_VERSUS_UNDERIVED_EXISTENCE_2 | `Causality.FinitelyGroundedPower` | inductive, Prop | i | 1 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| A3_EVENT_IDENTITY_CAUSAL_PRIORITY_4 | `Causality.EventIdentityProfiles.StatePairEvent` | structure | i | 0 | State-pair event identity: one identity condition for events. |
| A3_EVENT_IDENTITY_CAUSAL_PRIORITY_5 | `Causality.EventIdentityProfiles.OccurrenceEvent` | structure | i | 0 | Occurrence event identity: another identity condition. |
| ADMITTED_EXPLICABILITY_ROLE_2 | `Logic.FirstPrincipleRoles.LocalInexplicabilityRejection` | structure, Prop | i | 0 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| AVAILABLE_REASONS_ENHANCED_JUSTIFICATION_GENERATED_WARRANT_4 | `Logic.RegressDomains.GeneratedWarrant` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| CASE_SIGNATURE_INTERPRETATION_1 | `Case.Catholicism.Signature` | structure | i | 0 | The intended interpretation σ, contrasted with the model signature _2. |
| CLASSICAL_FIELD_2 | `Causality.DeiFiliusAttributeField.DeiFiliusAttributes` | structure, Prop | i | 0 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| CLOCK_1 | `Causality.MetricGrimReaper.PrivilegedClock` | structure | i | 0 | Privileged clock: a kind of clock. |
| CLOCK_2 | `Causality.MetricGrimReaper.TimeClock` | structure | i | 0 | Any strictly increasing time coordinate: a kind of clock. |
| DEMONSTRATION_IMMEDIATE_KNOWLEDGE_INFERENTIAL_WARRANT_4 | `Logic.RegressDomains.GeneratedWarrant` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| EPISTEMIC_ESTABLISHMENT_SKEPTICAL_SUSPENSION_INFINITE_REGRESS_4 | `Logic.RegressDomains.GeneratedWarrant` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| EXISTS_1 | `Causality.ExistsSenseMeaning.DomainExists` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| EXISTS_2 | `Causality.ExistsSenseMeaning.ActualExists` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| FORM_EQUALITY_EXALTATION_AND_ATTRIBUTION_1 | `Greek.NewTestament.Philippians.Christology.Letter` | structure | i | 0 | Philippians lexical presentation: the as-presented reading (lane B). |
| HAVING_WILL_OR_APPETITE_VERSUS_EXERCISING_3 | `Causality.AppetitePowerExercise.Exercise` | inductive | i | 0 | Exercise : Type is the evidence of an act of willing: the exercising reading. |
| I_AM_SPEECH_FORM_CONTEXTUAL_INTERPRETATION_1 | `Greek.NewTestament.John.AbrahamSaying.Narrative` | structure | i | 0 | Reported attribution (Narrative.attributes): the as-reported reading (lane B). |
| JUSTIFICATIONAL_STATUS_REFLECTIVE_ACCESS_RELIABLE_PROCESS_5 | `Logic.RegressDomains.GeneratedWarrant` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| MOTION_3 | `Causality.HoldingMotion.HeldMotion` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| NO_FIRST_MEMBER_1 | `Causality.EntireChainHead.CausalNoFirst` | structure, Prop | i | 0 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| NO_FIRST_MEMBER_2 | `Causality.EntireChainHead.OrderedNoFirst` | structure, Prop | i | 0 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| REASON_EXPLANATION_WARRANT_AND_REGRESS_6 | `Logic.RegressDomains.GeneratedWarrant` | inductive, Prop | i | 0 | Prop-valued inductive (type_former false): a predicate, a meaning by #2242's rule. |
| SELF_MOTION_3 | `Causality.SelfMotionSeparation.WholeParts` | structure, Prop | i | 0 | Prop-valued structure (type_former false): a predicate, a meaning by #2242's rule. |
| THROUGH_SELF_AND_THROUGH_ANOTHER_1 | `Explanation.AnselmUltimateSource.Context` | structure | i | 0 | Context.through is being-through, contrasted with a distinct efficient esse-cause (_2). |
| WHOLE_SERIES_EXPLANATORY_SUFFICIENCY_1 | `Explanation.WholeSeriesReason.EntailingWholeReason` | structure | i | 0 | Whole-series reason by truth-entailing discrimination: one reading of sufficiency (a Type because it carries its witness data), contrasted with _2. |
| WHOLE_SERIES_EXPLANATORY_SUFFICIENCY_2 | `Explanation.WholeSeriesReason.ReasonGuidedWholeExercise` | structure | i | 0 | Reason-guided whole exercise: the rival reading, contrasted with _1. |

## Retirements and what they clear

Each retirement's `would_mix` list below is copied from `truth senses ratchet --base a320ec4bd --json`: the arguments that mix senses only because the carrier was counted as a sense. In every one the carrier is the type of the frame, record or table the statements quantify over; no statement's declaration is the carrier itself, no resolution contrasts it with a sibling, and no `term_senses`, sense bridge or spec names it. The retirements change no other record.

**Field-level contrasts (review F1).** Retiring a carrier removes only the spurious carrier/sibling mixing. In two terms a real contrast lies between fields of the retired carrier, and those fields are not registered or tagged as senses, so it is now unflagged:
- RECEPTION_OF_ESSE_VERSUS_EXTERNAL_CAUSE: `EsseReceptionDefinitionFork.Frame.Communicates` versus `.Received`; argument 24c24419 (`SameSenseTransferFails`) is the communication-to-reception transfer.
- EVIL_DISAPPROVAL_AND_INTERNAL_OBJECTION: `EvilObjection.Critic.TruthApt` and `.Holds` carry TRUTH_APT and TRUE meanings.

Before, the carrier's allowlist entries were the only marker that these arguments involve several notions; the marker was spurious, the contrast is not. Follow-up #2253 tags these fields with `lean_parameters` (#1784) and registers `Communicates`/`Received` as senses where the term contrasts them.

**Delivered in #2253 (2026-12-02).**
- `Frame.Received` is tagged with RECEPTION_OF_ESSE_VERSUS_EXTERNAL_CAUSE_1 (`lean_parameters`). The Frame's own definition (`cd5ae150`) states that `Received` is the existing `EsseReceivedIn` relation, read one state at a time. It is therefore sense 1, not a new sense.
- `Frame.Communicates` is registered as the new sense RECEPTION_OF_ESSE_VERSUS_EXTERNAL_CAUSE_6, with its own definition (`897be08d`).
  - It is neither reception in a potency (sense 1) nor an external efficient cause of esse (sense 2).
  - The seven statements whose types reach it now link that definition: `UnitedCommunication`, `SameSenseTransfer`, `FurtherInterpretation`, `SameSenseTransferFails`, `TransferFork`, `Controls` and `IdentityScopeControl`.
- Computed mixing: of the 13 fork arguments, five then use senses 1 and 6 together. Each gets an honest bridge or a control flag, and the allowlist does not grow:
  - `855311f3` passes from communication to reception through the open bridge `SameSenseTransfer` (`90bf4b29`), whose docstring says it is that interpretive bridge. It is declared as a premise bridge.
  - `24c24419` derives the failure of that transfer. Following the owner decision of 2026-11-08, its conclusion `SameSenseTransferFails` is declared as the bridge, with role `conclusion`. The argument relates the two senses only negatively and passes from neither to the other.
  - `7a264b6b` derives the transfer fork (`TransferFork`): either the transfer holds or a countertuple exists. Its conclusion is declared as the bridge in the same way.
  - `c8076d32` and `42ba31ab` are premise-free finite controls, flagged `sense_mixing_control: true`.
  - The other eight arguments do not reach `Communicates` and still use sense 1 alone.
- `Critic.TruthApt` is tagged TRUTH_APT_1. It fills O'Connor's `TruthApt` binder in `MoralStatementsLackTruthValueReading` and `LackingTruthValueExcludesTruthReading` through `StrictTruthlessPolicy`, and that binder is already tagged TRUTH_APT_1.
- `Critic.Holds` stays untagged. It fills a binder whose statement reads TRUE_4, but `OwnTruePremise` speaks only of truth "under the critic's own interpretation", so its TRUE sense is not settled. An untagged parameter is unknown, not "no sense".
- The evil-objection arguments' computed mixing is unchanged: senses 2–4 of EVIL_DISAPPROVAL_AND_INTERNAL_OBJECTION, on the legacy allowlist. Tags add no definition links.

- **POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_7** (26 linking statements). Would mix if active: `179378e2-941b-54ea-96f0-79a3776b93b8`, `25ce9863-88ad-53e6-9d11-e3c13b937102`, `29240c05-c980-56c9-82cd-bf9633516003`, `2e366851-7743-5a2a-a046-989b1a2af992`, `3dd5c9b2-5f01-52f9-bf27-87cd5b832f1d`, `3fca8683-cb57-5a2c-8163-a416d16dfbc3`, `485ea590-894d-5bff-8165-74dbdbfdd3b4`, `573a635d-835e-53fe-9c46-55565500b446`, `5cc78212-0aaa-5311-bf35-d54228187ad3`, `6d8826ce-3c48-550b-b3f2-d488bb754968`, `70a8a65e-cd3a-5967-9a20-821e90c03548`, `9cc7d6da-16d9-5ad1-a490-7a6ccef09741`, `a89232bc-d768-5410-b010-82ba0230a889`, `e2538f07-b0f7-5274-b810-2c993bf5c33b`, `e91ac9e8-6ec9-5809-8428-7f145783c7d9`, `faa38eda-4ef1-5009-84e9-69036fc4f006`.
- **DOING_OTHERWISE_LAWFULNESS_AND_ABSENCE_1** (2 linking statements). Would mix if active: `3e6d2589-afc6-5c3c-a8bc-075190158bde`, `ba0149c2-629d-5410-8fa4-bc5d5dc9ff6c`.
- **RECEPTION_OF_ESSE_VERSUS_EXTERNAL_CAUSE_3** (18 linking statements). Would mix if active: `0a26eff0-44d9-531a-bb1a-713649f6625d`, `24c24419-407f-59c0-8a84-ca00021d2bf5`, `42ba31ab-e815-512d-906f-67b64eae56fe`, `46ce053d-17db-500c-816d-c29055d693a3`, `564f13a8-3f86-5936-8867-c2bc8397f04c`, `7a264b6b-0afc-5788-bfda-79f4f0833dd6`, `855311f3-b2f5-577c-9aad-776d6eeb20f3`, `888b3cb6-6b58-5e02-a86b-e8a5ed865319`, `c8076d32-3fb5-59f9-9674-f05cb47b4cf3`, `d582867d-734a-5331-95ac-a0cdf4e7e731`, `e6af6938-4a1a-53dc-9239-ab95073760a2`, `ecaadc17-38bd-505e-8bf1-ac737f8bb06c`, `f867d897-8fa0-5b34-ae35-bd0ae734fd5a`.
- **EVIL_DISAPPROVAL_AND_INTERNAL_OBJECTION_1** (8 linking statements). Would mix if active: `27fab0f5-5bd1-5a8e-9c2c-e600e1f6119b`, `bd363c47-866c-5b76-9826-c550870e5b90`, `d2c273bc-ba4a-5135-93e9-dc012a905c32`, `d9df15d3-a27b-504d-9084-9eb76129da35`, `ed68067b-7533-5bfb-901f-c1e6b05c5626`.
- **AVERAGE_WELFARE_TOTAL_WELFARE_AND_MORALLY_1** (1 linking statements). Would mix if active: `98c5ffd2-1a2a-5fc4-aa85-5b373fb23c99`.
- **CAN_DUTY_RETENTION_ACTION_IDENTITY_1** (9 linking statements). Would mix if active: `041a6b3e-e58d-5e24-8569-5ad63f03ea32`, `0b6fa976-d98b-5314-9d34-d2ab051b3c53`, `2faea4b7-4c22-5b6d-b77f-9961f1bfc9a0`, `41522c3c-3858-53b4-9d6e-172c0cfa0f25`, `43d33423-7d9f-53dc-8c4b-8e17b66d5c88`, `96c1d679-f776-58c7-93dc-1dcb812390a7`, `b7823941-1f74-5622-90ed-c8efd55cebbb`, `e1bb1eb8-bfeb-5d44-a648-a09c731fb98f`, `e2ec8238-9f7f-5ab7-87f5-768aa07a2a7c`.
- **PROVABLE_AND_THEOLOGICAL_PROOF_STANDARD_1** (13 linking statements). Would mix if active: `237df743-a5da-582e-8f0e-59706df6c4a2`, `4516376e-a222-514e-8656-df7284076987`, `56be2c60-6ec3-5399-bc6b-4fc0ce581641`, `9a09031b-fa26-58a4-933e-93ab86c1e353`, `b71e8264-9ca2-5abb-a580-688ff5e5b484`.

The allowlist shrinks by 127 sense items (54 entries removed outright, 17 narrowed; 821 arguments remain listed, from 861). 40 of those items (NECESSARY, NONNECESSARY_VERSUS_CONTINGENT_ROOT, WELL_FOUNDEDNESS_AND_ANTI_BRUTE_ROOT, WELL_FOUNDEDNESS_OF_THE_SELECTED_RELATION, NECESSITY_OF_ONE_INDIVIDUAL_VERSUS_NECESSARY, INTRINSIC_PRODUCTIVE_CONTRIBUTION_VERSUS_SOURCE_BACKED) were already removable at the base, after #2244's inclusions; the other 87 are cleared by these retirements.

## Next candidates

- **NECESSARY_11** (`Modal.Frame`): done in slice 2 (2026-11-29). The frame box became NECESSARY_17 (`TruthCore.Modal.FrameBox.FrameNecessaryAt`, with `Iff.rfl` links to `Holds`'s box clause, Kant `NecessaryAt` and the T schema premise), the schema bridges were relabelled 11→17, the carrier co-mention bridges 11→2 were dropped, and NECESSARY_11 was retired as `not_a_meaning`. Open: 53 further statements whose Lean bodies use the box, the diamond or possibility over a frame (a text heuristic, with false positives) (modal research laws, `NecessaryIfExistent`, subtraction possibility statements) and still link only the frame vocabulary; linking them to NECESSARY_17 needs a per-argument check for new mixing.
- **JOINT_CAUSE_VERSUS_MEMBERSHIP_EDGE_EXERCISE_1** (8 entries) is a carrier, but its record has one other sense, so retirement would leave a one-sense disambiguation; the record needs dissolving or a real second meaning first.
- **MAXIMAL_IN_A_SELECTED_PERFECTION_GREATEST_5** needs the root-route bundle audit re-reviewed and one bridge rerouted.
- **SAME_ACT_DETERMINISTIC_RESPONSE_AND_NECESSARY_1** needs argument 0e335f77's four bridges rerouted between the remaining senses first.
- The field-carried meanings (Plato `Forms.Vocabulary`, `ParticipationChallenges`, `MotionModel`, `TruthSemantics`, the case `Signature` predicates, the Kant `Ontic` model) should be re-pointed to their projections; that is a separate correction, not a retirement.
