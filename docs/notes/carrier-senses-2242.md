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

Counts: 118 senses on 75 declarations: (i) meaning 81, (ii) carrier, retired 7, (iii) unclear 30 (the table lists 29 such rows). Slice 3 (#2323) decided the 29 rows: 15 re-pointed, 3 retired, 10 kept as meanings unchanged, 1 blocked; see "Slice 3 (#2323)" below. The Class and Evidence columns keep the #2242 text with the outcome appended to the class.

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
| WORLD_RELATIVE_EXISTENCE_METAPHYSICAL_ESSE_NECESSITY_1 | `German.Kant.CosmologicalInference.Ontic` | structure | iii; re-pointed (#2323) | 33 | Resolution names "world-relative candidate existence (DEF-KANT-ONTOLOGICAL-MODEL)" as a sense and flags the live ExistsAt-versus-esse fork; the meaning is the ExistsAt field. Re-point, do not retire. |
| MAXIMAL_IN_A_SELECTED_PERFECTION_GREATEST_5 | `Causality.MaximumDefinitionFork.Frame` | structure | iii; retired (#2323) | 11 | A carrier by its resolution ("bridge vocabulary relating the senses, not a reading"), but its record maxime-ens.json is in a reviewed root-route bundle audit (scripts/bundle_audit.py) and an argument bridges Frame to MAXIME through statement c323e046; retirement needs the audit re-reviewed and that bridge rerouted. Would narrow 11 entries. |
| POSSIBLE_UNIVERSAL_CAUSATION_ACTUAL_EXERCISE_1 | `German.Kant.CosmologicalInference.Ontic` | structure | iii; re-pointed (#2323) | 10 | Same Ontic model; its Causes field may be the intended sense of possible causation. |
| JOINT_CAUSE_VERSUS_MEMBERSHIP_EDGE_EXERCISE_1 | `Causality.JointGroups.Groups` | structure | iii; blocked (#2323) | 8 | A carrier by its DEF ("Groups is a container of contributor and enabling-condition event sets"; its arguments call it the "joint-record dictionary"), but the record has only one other sense (suffices): retiring it would leave a one-sense disambiguation, which truth check rejects, and four arguments declare it in term_senses. The record would have to be dissolved or re-forked, which the retirement governance does not cover. |
| UNITING_CAUSE_VERSUS_EFFICIENT_CAUSE_4 | `Causality.ComposerTemporalDefinitionFork.Frame` | structure | iii; re-pointed (#2323) | 5 | Frame carries EfficientAt (efficient activity at a time), a candidate reading of efficient cause. |
| ONTIC_GROUNDING_LOCAL_LAW_SATISFACTION_PREDICTIVE_2 | `Epistemology.UltimateExplanation.Profile` | structure | iii; re-pointed (#2323) | 4 | Same Profile; the term lists local law satisfaction as a reading. |
| REASON_CUSTOM_PRACTICAL_RELIANCE_AND_EPISTEMIC_3 | `Modern.Hume.Induction.Verdict` | inductive | iii; meaning, kept (#2323) | 4 | Verdict (entitled, withheld, unsettled): values may be the epistemic readings. |
| REASON_CUSTOM_PRACTICAL_RELIANCE_AND_EPISTEMIC_4 | `Modern.Hume.Induction.Assessment` | structure | iii; re-pointed (#2323) | 4 | Same Assessment. |
| SAME_ACT_DETERMINISTIC_RESPONSE_AND_NECESSARY_1 | `Modal.SelectedEffectBridge.OutputProfile` | structure | iii; retired (#2323) | 4 | DEF reads as a carrier ("act-output overlay"), but argument 0e335f77 routes four sense_bridges (_2.._5 → _1) through it; retirement needs those bridges reworked first. |
| ONTIC_GROUNDING_LOCAL_LAW_SATISFACTION_PREDICTIVE_6 | `Modern.Hume.Induction.Assessment` | structure | iii; meaning, kept (#2323) | 3 | Assessment records reliance, foundation and verdict: possibly the normative-entitlement reading. |
| REPORTED_MESSIANIC_EXALTATION_DIVINE_AUTHORITY_3 | `Case.Catholicism.Signature` | structure | iii; re-pointed (#2323) | 3 | DEF-SKELETON-OPEN-PREDICATES: the meanings are Signature fields; the sense is mis-pointed at the structure (lane B). |
| DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_1 | `Logic.Regress.Graph` | structure | iii; re-pointed (#2323) | 2 | Resolution: "Graph dependence records only directed structure", i.e. a structural reading of dependence. |
| REASON_OR_CAUSE_OF_EXISTENCE_1 | `Explanation.ExistencePSR.Reason` | inductive | iii; re-pointed (#2323) | 2 | Reason (intrinsic or circumstance) classifies candidate reasons; may be the meaning of "reason". |
| SHARED_GROUP_RECORD_FOR_FACT_GROUNDS_2 | `Causality.JointGroups.Groups` | structure | iii; re-pointed (#2323) | 2 | Same container as JOINT_CAUSE_1, but this term names the shared group record itself. |
| WHY_THIS_COMPLETE_HISTORY_DIAGONAL_RIGID_1 | `Explanation.ActualWorldGap.Case` | structure | iii; re-pointed (#2323) | 2 | Case defines the rigid total-history fact, one of the readings the term lists. |
| DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_6 | `Explanation.ExistencePSR.Reason` | inductive | iii; re-pointed (#2323) | 1 | Same Reason type. |
| ETERNITY_AND_STABLE_DURATION_5 | `Causality.EternityDefinitionFork.Frame` | structure | iii; retired (#2323) | 1 | Frame carries an independent primitive Eternal, a candidate meaning of eternity. |
| FORGIVENESS_AUTHORITY_AS_REPORTED_OR_HISTORICALLY_2 | `Case.Catholicism.Signature` | structure | iii; re-pointed (#2323) | 1 | As above (Signature fields; lane B). |
| IF_THE_NORMALLY_NECESSARY_PUBLIC_CONTRIBUTOR_1 | `Modal.CounterpossibleConservativity.State` | inductive | iii; meaning, kept (#2323) | 1 | State distinguishes normal from repair contexts, possibly the counterpossible reading itself. |
| POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_3 | `Causality.CausalPowerConcreteness.IntendedProfile` | structure | iii; meaning, kept (#2323) | 1 | Profile that builds in the required causal interpretation ("the weaker #1094 contract"): arguably an interpretation, not only a dictionary. |
| RELATIVE_EXPRESSIVE_MEMBERSHIP_PRAGMATIC_ADOPTION_4 | `Logic.Verificationism.Language` | structure | iii; re-pointed (#2323) | 1 | Language may carry the ambient-truth reading of the term. |
| REPEATABLE_FEATURE_ORIGIN_VERSUS_INDIVIDUAL_ACCIDENT_1 | `Causality.AccidentalFeatureOrigin.RoleSchema` | structure | iii; meaning, kept (#2323) | 1 | RoleSchema fixes Feature as a repeatable kind, which is the term's first reading. |
| SAME_SHIP_1 | `Mereology.TheseusIdentity.Stage` | inductive | iii; meaning, kept (#2323) | 1 | Stage distinguishes occurrence from numerical bearer; may be the reading. |
| FORM_EQUALITY_EXALTATION_AND_ATTRIBUTION_2 | `Case.Catholicism.Signature` | structure | iii; meaning, kept (#2323) | 0 | As above (Signature fields; lane B). |
| GROUNDING_COMPLETE_GROUNDS_REASON_PROJECTION_1 | `Explanation.GroundingBaseline.Extension` | structure | iii; re-pointed (#2323) | 0 | Extension adds independent world-indexed grounds, a candidate meaning of grounding. |
| I_AM_SPEECH_FORM_CONTEXTUAL_INTERPRETATION_2 | `Case.Catholicism.Signature` | structure | iii; re-pointed (#2323) | 0 | As above (Signature fields; lane B). |
| LAW_CONSISTENCY_CONDITIONAL_UNIQUENESS_REPRESENTED_REALIZATION_2 | `Epistemology.UltimateExplanation.Profile` | structure | iii; meaning, kept (#2323) | 0 | Profile is the local law (allowed-successor relation); "local law" readings are listed in the term. |
| POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_5 | `Causality.CausalPowerConcreteness.EsseIntendedProfile` | structure | iii; meaning, kept (#2323) | 0 | Esse-extended intended profile; same question as _3. |
| RESPECT_2 | `Causality.NecessarySimplePlurality.Respect` | inductive | iii; meaning, kept (#2323) | 0 | "The respect type of a constructed finite model": carrier-like, but linked by no mixing; nothing to gain. |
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
  - Its meaning is distinct from reception in a potency (sense 1) and from an external efficient cause of esse (sense 2). Whether a communication of the soul's esse also is such a reception is the open `SameSenseTransfer`.
  - The seven statements whose types reach it now link that definition: `UnitedCommunication`, `SameSenseTransfer`, `FurtherInterpretation`, `SameSenseTransferFails`, `TransferFork`, `Controls` and `IdentityScopeControl`. `UnitedCommunication` never states `Received`, so its old over-link to sense 1 is dropped (the same over-link on `SelectedUnion` and `CommunicatedActIsSoulEsse` involves no sense 6 and is left as it is).
- Computed mixing: of the 13 fork arguments, five then use senses 1 and 6 together. Each gets an honest bridge or a control flag, and the allowlist does not grow:
  - `855311f3` passes from communication to reception through the open bridge `SameSenseTransfer` (`90bf4b29`), whose docstring says it is that interpretive bridge. It is declared as a premise bridge.
  - `24c24419` derives the failure of that transfer. Its countertuple premise `FurtherInterpretation`, which uses both senses, is declared as its own bridge, and following the owner decision of 2026-11-08 its conclusion `SameSenseTransferFails` is declared with role `conclusion`. The argument relates the two senses only negatively, passes from neither to the other, and neither bridge asserts an inclusion.
  - `7a264b6b` derives the transfer fork (`TransferFork`): either the transfer holds or a countertuple exists. Its conclusion is declared as the bridge in the same way. The fork is only a case split resting on excluded middle: it licenses no passage and asserts no inclusion.
  - `c8076d32` and `42ba31ab` are premise-free finite controls, flagged `sense_mixing_control: true`.
  - The other eight arguments do not reach `Communicates` and still use sense 1 alone.
- `Critic.TruthApt` is tagged TRUTH_APT_1. It fills O'Connor's `TruthApt` binders through `StrictTruthlessPolicy`: the binder of `MoralStatementsLackTruthValueReading` is already tagged TRUTH_APT_1, and `LackingTruthValueExcludesTruthReading` is that sense's own declaration.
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

## Slice 3 (#2323): outcomes for the (iii) rows

Each row was read again against its definition, its disambiguation's resolution, the Lean declaration and the statements and argument records that use it. The outcome is one of four:

- **Re-pointed.** The sense is a meaning, but the Type-valued declaration was too wide. A declaration-only re-point (#2292 rule; [decision](../decisions/2026-11-29-01-misregistered-senses.md)) gives the sense the field or predicate that carries the meaning. The id, label, `definition_id` and definition text stay. The definition's own `lean_declaration` stays the structure, which bundles the vocabulary. The definition note and the resolution each gained one sentence citing #2323.
- **Retired.** The sense is the frame or overlay that other senses are stated over. It is retired as `not_a_meaning` with reference #2323.
- **Kept.** The Type-valued declaration is the meaning, or no single field carries it. No record changed.
- **Blocked.** The sense is a carrier, but retiring it needs a prerequisite that this slice did not do.

| Sense | Outcome | New declaration or reason |
| --- | --- | --- |
| WORLD_RELATIVE_EXISTENCE_METAPHYSICAL_ESSE_NECESSITY_1 | re-pointed | `German.Kant.CosmologicalInference.Ontic.ExistsAt`. The resolution names world-relative candidate existence as the sense; Ontic also carries the frame and Causes. |
| POSSIBLE_UNIVERSAL_CAUSATION_ACTUAL_EXERCISE_1 | re-pointed | `Ontic.Causes`, the supplied actual causal edge that PossibleCauseAt (_2) selects at an accessible world. |
| UNITING_CAUSE_VERSUS_EFFICIENT_CAUSE_4 | re-pointed | `Causality.ComposerTemporalDefinitionFork.Temporal`, the existential-time efficient relation (activity at some admitted time). Sense 4 is neither the Frame profile (which also bundles Unites, the selected-time Current reading and the uncalibrated Attributed primitive) nor the calibration claim `TemporalDefinition`, which stays OPEN. After review, the resolution and the definition note say so. |
| ONTIC_GROUNDING_LOCAL_LAW_SATISFACTION_PREDICTIVE_2 | re-pointed | `Epistemology.UltimateExplanation.Follows`. Local law satisfaction is a trace following the profile; Profile is only the supplied rule. |
| REASON_CUSTOM_PRACTICAL_RELIANCE_AND_EPISTEMIC_4 | re-pointed | `Modern.Hume.Induction.Assessment.relies`. Practical reliance; the record also holds the foundation and the verdict (_3). |
| REPORTED_MESSIANIC_EXALTATION_DIVINE_AUTHORITY_3 | re-pointed (lane B) | `Case.Catholicism.Signature.ClaimedDivineAuthority`, one of the fields DEF-SKELETON-OPEN-PREDICATES lists. |
| FORGIVENESS_AUTHORITY_AS_REPORTED_OR_HISTORICALLY_2 | re-pointed (lane B) | `Signature.ClaimedDivineAuthority`, as above. |
| I_AM_SPEECH_FORM_CONTEXTUAL_INTERPRETATION_2 | re-pointed (lane B) | `Signature.ClaimedDivineAuthority`, as above. |
| DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_1 | re-pointed | `Logic.Regress.Graph.edge`. "Graph dependence records only directed structure": the edge is that structure. |
| DEPENDENCE_SOURCE_AND_WARRANT_ACROSS_REGRESS_6 | re-pointed | `Explanation.ExistencePSR.Model.explains`. Reason/existence-fact explanation is the explains relation; the `Reason` inductive only classifies candidate reasons (intrinsic or circumstance). |
| REASON_OR_CAUSE_OF_EXISTENCE_1 | re-pointed | `ExistencePSR.Model.explains`, as above. |
| SHARED_GROUP_RECORD_FOR_FACT_GROUNDS_2 | re-pointed | `Causality.JointGroups.Exercise`. The causal-exercise use of the shared record. Sense _1's `AutonomousFullGround` reuses the bare `Groups` as well, so `Groups` did not tell the two uses apart. |
| WHY_THIS_COMPLETE_HISTORY_DIAGONAL_RIGID_1 | re-pointed | `Explanation.ActualWorldGap.Case.total`, the rigid total-history fact. |
| RELATIVE_EXPRESSIVE_MEMBERSHIP_PRAGMATIC_ADOPTION_4 | re-pointed | `Logic.Verificationism.Language.holds`, ambient truth in the metalanguage. Object-language evaluation stays _3. |
| GROUNDING_COMPLETE_GROUNDS_REASON_PROJECTION_1 | re-pointed | `Explanation.GroundingBaseline.Extension.grounds`. Extension also carries the Ontic frame and efficient causes, which are a different interpretation. |
| MAXIMAL_IN_A_SELECTED_PERFECTION_GREATEST_5 | retired | `MaximumDefinitionFork.Frame` is the calibration profile the resolution calls "bridge vocabulary relating the senses, not a reading". Its primitive Maxime ranges over the readings (MaximalDefinition, GreatestDefinition, StrictDefinition), and the remainder control shows it may match none. |
| ETERNITY_AND_STABLE_DURATION_5 | retired | `EternityDefinitionFork.Frame` is the calibration frame of sense _1's primitive Eternal (module doc: "Analyst calibrations of the root's independent primitive Eternal predicate"). |
| SAME_ACT_DETERMINISTIC_RESPONSE_AND_NECESSARY_1 | retired | `SelectedEffectBridge.OutputProfile` is an overlay of an Ontic with one selected source and two stipulated assignments. The meanings are the predicates stated over it (LocallyDeterministic, SameActEverywhere, StableActOutput, RealizedOutputs). |
| REASON_CUSTOM_PRACTICAL_RELIANCE_AND_EPISTEMIC_3 | kept | `Verdict` (entitled, withheld, unsettled) is the entitlement classification itself. No narrower declaration carries it, and a re-point would change no reach. |
| ONTIC_GROUNDING_LOCAL_LAW_SATISFACTION_PREDICTIVE_6 | kept | A meaning (normative entitlement) that the `Assessment` record carries. It is open whether its field is `verdict` or `relies` together with `reasonFounded`, so no re-point was made. |
| IF_THE_NORMALLY_NECESSARY_PUBLIC_CONTRIBUTOR_1 | kept | `CounterpossibleConservativity.State` (normal or repair) is the context distinction the counterpossible reading turns on. |
| POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_3 | kept | `IntendedProfile` is an interpretation contract (the weaker #1094 contract). The resolution contrasts it with the esse-extended profile _5 and the frame. |
| POWER_IMPLIES_CONCRETE_VERSUS_A_CAPACITY_5 | kept | `EsseIntendedProfile`: the esse-extended contract, contrasted with _3. |
| REPEATABLE_FEATURE_ORIGIN_VERSUS_INDIVIDUAL_ACCIDENT_1 | kept | `RoleSchema` fixes Feature as a repeatable kind, which is the term's first reading ("Feature means a repeatable qualitative kind"). The meaning lies in the sort, not one field. No allowlist entries. |
| SAME_SHIP_1 | kept | The meaning is identity of the numerical bearer as against occurrence (`Stage`). Blocker for a re-point: no declaration states bearer equality by itself; Gradual, Material and Distinct state it inline. |
| RESPECT_2 | kept | Its definition records it as the contrasting sense to the intended respect carrier RESPECT_1: a finite model's respect type, never read as a claim about real respects. The contrast is the meaning. It has no linking statements. |
| LAW_CONSISTENCY_CONDITIONAL_UNIQUENESS_REPRESENTED_REALIZATION_2 | kept | Shares DEF `58d12f26` with ONTIC_2. The resolution reads it both as consistency (`Follows`) and as conditional uniqueness (`Deterministic`), so no single declaration was chosen. No allowlist entries. |
| FORM_EQUALITY_EXALTATION_AND_ATTRIBUTION_2 | kept (lane B) | Blocker for a re-point: the resolution names both "actual self-claims" and "actual divine identity", so it is open which Signature field is meant. No allowlist entries. |
| JOINT_CAUSE_VERSUS_MEMBERSHIP_EDGE_EXERCISE_1 | blocked | A carrier by its definition. Retirement would leave a one-sense disambiguation, and four arguments name it in `term_senses` (ee32f7af, af279ff2, 32183197, 931b4287). The prerequisite is to register the record's further meanings (the membership edge in `Groups`, actual exercise `Exercise.exercised`) as their own definitions and senses, or to dissolve the record. |

**Independent semantic challenge** of PR #2413 at head 01888e386 (2026-12-09): REPAIR, no P1. It verified the re-points, the three retirements, the rerouted bridges (a valid #1558 premise-internal set for SAME_ACT), the three neutral markers and the kept and blocked rows. Its P2 and P3 findings were repaired:
- UNITING_4 wording;
- relating lemmas;
- marker and mixing counts;
- follow-ups.

The re-challenge at f5115ba19 returned ACCEPT, with no P1 or P2. It checked that the module compiles and that the lemmas say what the prose claims. Axioms: none for most lemmas; `Quot.sound` for `follows_unique_of_deterministic`; `propext` and `Quot.sound` for `groups_underdetermine_exercise`. None of them is a result. Its three P3 wording fixes are applied:
- the UNITING_4 fork sentence;
- the scope of `groups_underdetermine_exercise`;
- the PR body's claim-vs-type line.

**Prerequisites done.**
- Argument 87f32a9c: the sense bridge MAXIMAL_5→_4 through `MoreInBeingTracksDegree` (c323e046) is dropped. That premise relates MoreIn to represented degree, so the passage it supports is maximal (_6) to greatest-degree (_4), which the argument already declares through its conclusion bridge. Its spec `specs/term-sense-forks-3.toml` is updated to match.
- Argument 0e335f77: its four premise-internal bridges X→SAME_ACT_1 through the certificate 1822b59d are now three bridges _2→_4, _3→_4 and _5→_4 through the same premise. _4 is StableActOutput, the conjunct the argument uses. Its spec `specs/nar-grafts.toml` is updated to match.
- The bundle audits that pin `maxime-ens.json` and `skeleton-open-predicates.json` are re-pinned, with a re-review sentence appended to each finding.

**Neutral markers (consequential: they clear a base allowlist entry).** After SHARED_GROUP_2 moved to `Exercise`, the untagged `autonomous` binder kept the _2 link used, through #2352's explicit-binder rule. Before the re-point, the inclusion `AutonomousFullGround ⊑ Groups` had set it aside.

`mixed-fact-ground-vs-causal-record.json` now marks `autonomous` neutral in three declarations. The binder classifies facts as autonomous. Every current filling is a theorem variable, `mixedAutonomous`, or `autonomous := f = other ()`, and none states either use of the record. Per `truth senses ratchet --base 5ad3e71ba --json`, the three markers clear the following SHARED_GROUP_1/_2 mixing:

| Declaration | Clears |
| --- | --- |
| `ExistenceIngredient.AutonomousFullGround` | 1c202ab4, 6558769c (AUTONOMOUS-GROUND-NECESSARY-BEING) and cf7d1a04, which is allowlisted at the base |
| `ExistenceIngredient.AutonomousExistenceIngredient` | cf7d1a04 |
| `AutonomousGroundNecessity.AutonomousFactsNecessaryAt` | nothing at this head |

The independent challenge accepted all three: every filling is a fact-autonomy classifier, and the markers hide nothing.

**Mixing.** `truth senses ratchet --base 5ad3e71ba` lists:
- the 3 retirements, with the arguments each would mix if active:
  - ETERNITY_5: 99d3480d.
  - MAXIMAL_5: 72b49ae6, 87f32a9c, 9277c8cb, 963f8e06, 9846490f, 99175796, b9a89aa5, c70736c4, f35f4105, f74369e3.
  - SAME_ACT_1: 0e335f77, 42ae4ae2, 8bd1f7cb, ba0149c2.
- the 15 re-points, with the arguments whose mixing each removes:
  - REASON_CUSTOM_4: 6a48955d.
  - WORLD_RELATIVE_1: 8f822ee4, c8601f6e.
  - SHARED_GROUP_2: 40f8187f and cf7d1a04.
  - ONTIC_2: 26132ce6, 40ec5f77, 830e85d8.
  - UNITING_4: 0f804637, fcb4b871.
  - the other re-points: none.
- the 3 neutral markers.

The allowlist loses 23 entries or items (15 whole entries, 8 narrowed), and gains none. cf7d1a04, allowlisted at the base, is among the whole entries removed.

**Residue.** These statements link a re-pointed sense's definition and disambiguation, but their type does not reach the new declaration (`corpus/sense-inclusions.json`). Each still counts as a use of the sense only where #2352's binder rule applies; none was relinked here.
- DEPENDENCE_1: 0391e4d0, 469b92a8, 654eead1, 2bc46588, 95fb2244, da3facd6, c638c6f7, 913dbfbc, c0f4a346, 441504f9.
- UNITING_4: 92f8f0c4, d15ded6f, 1ad18c70.
- REASON_CUSTOM_4: ce5a4969, 64e90f35, f2b6e95f, dc6f1fd9, 5ac01ada, 7a397053, f273e256. e519065f has no Lean declaration; it is also residue for ONTIC_2.
- SHARED_GROUP_2: 9e43b06d, 809d95fb, 8edb1aa2, 996d8cb2.
- REASON_OR_CAUSE_1: 0879cb85.
- POSSIBLE_1: 3a36ca3e.
- GROUNDING_1: c331d37f.

Follow-up: relink each residue statement to the sense its type does reach, or record why the link stays.

**Field-level contrasts and split definitions.**
- Retiring ETERNITY_5 leaves the contrast between `EternityDefinitionFork.Frame.Eternal` and `.EndlessLife` (endless successive life) inside the frame without a registered sense. The same holds for MAXIMAL_5's calibrations: they relate senses _6, _4 and strict supremacy through the primitive Maxime.
- Several definitions now carry senses that point at different declarations of one structure:
  - `beb654a7` (Ontic): ExistsAt and Causes.
  - `58d12f26` (Profile): Follows, and Profile for LAW_2.
  - `72c8b5b3` (Assessment): relies, and Assessment for ONTIC_6.
  - `ff8bf1d7` (Groups): Exercise, and Groups for JOINT_CAUSE_1.
  - `ac767549` (Signature): ClaimedDivineAuthority, and Signature for FORM_EQUALITY_2.
  - `cb0b59e9` (Language): holds, and Language for MEANINGFUL_3.

  Splitting such a definition into per-field records is a separate correction.

**Relating lemmas.** The re-point rule asks for Lean lemmas relating the new declaration to the old one and to the senses it was confused with. Following the NECESSARY_17 precedent, `TruthCore.Causality.CarrierRepointLinks` states them where the new declaration is not a bare field projection of the old structure. Nothing in it is registered as a result.

- **`Temporal` (UNITING_4)** is a definition over `Frame`.
  - `temporal_iff` unfolds it.
  - `current_temporal`: the selected-time `Current` implies it.
  - `temporal_not_current`: a past-only frame shows the converse can fail. The converse is the separate commitment `GlobalPersistence`, from which the frozen result `PersistenceStrength` derives `UniterPersistence`.
  - `temporalDefinition_iff`: the OPEN calibration `TemporalDefinition` is a claim about `Attributed`.
- **`Follows` (ONTIC_2)** is a predicate over `Profile`.
  - `follows_iff` unfolds it.
  - `follows_unique_of_deterministic`: under the conditional-uniqueness reading `Deterministic` (named by the shared definition, LAW_2), at most one trace follows a profile.
- **`JointGroups.Exercise` (SHARED_GROUP_2)** is a separate structure that contains a `Groups` record as its field `groups`; it is not a field of `Groups`.
  - `exercise_jointlySufficient_iff`: joint sufficiency is stated through the record's members and effect.
  - `groups_underdetermine_exercise`: the `Groups` record does not fix the exercise content. Scenario occurrence varies independently of the record, so two exercises over one record differ in joint sufficiency.
  - A separate reason for the re-point, which the lemma does not show: sense 1's `AutonomousFullGround` is also stated over `Groups`, so the bare record did not distinguish the two uses.
- **`ExistencePSR.Model.explains` (DEPENDENCE_6, REASON_OR_CAUSE_1)** is a field of `Model`, not of the old declaration `Reason`. Its type relates `Reason` tokens to existence facts at a world.
  - `explains_free_over_ontic`: the ontology, including `Ontic.Causes`, which the cause sense REASON_OR_CAUSE_2 is stated with, leaves `explains` unconstrained as a structure. `Sound` constrains it only through `ExistsAt`.
  - The existing certified case of `psr-explanation-cause.json` already separates the two senses.

**Pure projections.** These re-points get no separate lemma:
- `Ontic.ExistsAt`, `Ontic.Causes`
- `Assessment.relies`
- `Graph.edge`
- `Case.total`
- `Language.holds`
- `Extension.grounds`
- `Signature.ClaimedDivineAuthority`

The projection's type is the relation to the old structure, and no non-vacuous lemma relating them exists. For `Assessment.relies` the relation to the confused entitlement sense _3 is the OPEN bridge `RelianceRequiresEntitlement`, which no lemma may assert. Whether the rule needs more for pure projections is the policy question #2414.

## Next candidates

- **NECESSARY_11** (`Modal.Frame`): done in slice 2 (2026-11-29). The frame box became NECESSARY_17 (`TruthCore.Modal.FrameBox.FrameNecessaryAt`, with `Iff.rfl` links to `Holds`'s box clause, Kant `NecessaryAt` and the T schema premise), the schema bridges were relabelled 11→17, the carrier co-mention bridges 11→2 were dropped, and NECESSARY_11 was retired as `not_a_meaning`. Open: 53 further statements whose Lean bodies use the box, the diamond or possibility over a frame (a text heuristic, with false positives) (modal research laws, `NecessaryIfExistent`, subtraction possibility statements) and still link only the frame vocabulary; linking them to NECESSARY_17 needs a per-argument check for new mixing.
- **JOINT_CAUSE_VERSUS_MEMBERSHIP_EDGE_EXERCISE_1** (8 entries) is still blocked (slice 3). It is a carrier, but its record has one other sense, so retirement would leave a one-sense disambiguation. The record needs dissolving, or its membership-edge and exercise meanings registered, first.
- **MAXIMAL_IN_A_SELECTED_PERFECTION_GREATEST_5** and **SAME_ACT_DETERMINISTIC_RESPONSE_AND_NECESSARY_1**: done in slice 3 (#2323).
- **Slice 3 residue** (#2323):
  - Relink the residue statements listed above.
  - Re-point SAME_SHIP_1 once a bearer-equality declaration exists. Re-point FORM_EQUALITY_2, LAW_CONSISTENCY_2 and ONTIC_6 once their field is settled.
  - Split the structure-versus-field definitions, DEF-HUME-INDUCTION-PRACTICE (`72c8b5b3`) among them, per the decision entry.
- **ETERNITY_5 / EndlessLife** (#2323): if a root-route argument ever uses `EndlessDefinition`, register `EternityDefinitionFork.Frame.EndlessLife` as a declared surrogate sense of ETERNITY_AND_STABLE_DURATION, so the Eternal-versus-EndlessLife contrast is checked.
- **MAXIMAL_5 / Maxime** (#2323): the calibrations MaximalDefinition, GreatestDefinition and StrictDefinition relate the primitive `Maxime` to senses _6, _4 and strict supremacy. Register `Maxime` as a sense only if an argument states the superlative through the primitive itself rather than through a calibration.
- The field-carried meanings (Plato `Forms.Vocabulary`, `ParticipationChallenges`, `MotionModel`, `TruthSemantics`) should be re-pointed to their projections; that is a separate correction, not a retirement. The case `Signature` and Kant `Ontic` rows of the (iii) class were re-pointed in slice 3.
