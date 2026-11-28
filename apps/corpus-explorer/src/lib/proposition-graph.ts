import { legacyUuid } from "./corpus-ids";
import type { ClosureReason, FloorEntry, FrontierReport, StatementStatus } from "./site-state";

/**
 * Derived proposition graph for the /graph page (#161).
 *
 * This is a view over the typed corpus records, never a canonical model
 * (docs/corpus-model.md, "Composition and visualization"). Statements and
 * inference applications are separate node kinds, so a logical step is always
 * premises → inference → conclusion (invariant 10). Relations stay a distinct,
 * non-inferential edge kind.
 *
 * Every status, closure, stage, dependent count and default target is read
 * from the build-time `truth frontier --json` report (#507); this module
 * only joins it with the records for display and never recomputes it.
 */

export const DEFAULT_ROOT_STATEMENT_ID = legacyUuid("statement", "STMT-CATHOLICISM-TRUE");

export type GraphStatus = StatementStatus;

export const GRAPH_STATUSES: ReadonlyArray<{ id: GraphStatus; label: string; description: string }> = [
  {
    id: "proved",
    label: "Verified consequence",
    description: "A checked derivation (a registered weakening of a stronger version included); its premises may remain unestablished.",
  },
  {
    id: "transcription",
    label: "Transcription or restatement only",
    description:
      "Conclusion only of transcription results (invariant 16): declared in the result record, or a proof that applies one premise or only assembles premises; or of results whose premises restate it over free parameters (#2190). Verified, but not progress by itself. It is closed (off the frontier) only when every premise of such a result is closed.",
  },
  {
    id: "self-evident",
    label: "Self-evident",
    description:
      "Marked self_evident, and its floor basis criterion holds on the current records (#500). A marking whose criterion fails closes nothing and takes the next status.",
  },
  {
    id: "defended",
    label: "Alternatives refuted",
    description: "Every recorded alternative is refuted by a verified argument whose premises are all established.",
  },
  { id: "alternative", label: "Alternative", description: "Recorded as an alternative to another statement." },
  { id: "objection", label: "Objection", description: "Recorded as an objection attacking another statement." },
  {
    id: "open",
    label: "Open premise",
    description:
      "Premise of an argument that is not closed: not proved (other than by a transcription from closed premises), self-evident or defended. The frontier.",
  },
  {
    id: "derived",
    label: "Intermediate step",
    description: "Output of an inference step that is not an argument conclusion with a result.",
  },
  { id: "source-only", label: "Source reading only", description: "Stated by a source; no argument uses it yet." },
];

export type FrontierDepth = "bare" | "supported" | "stated";

export type CorpusStatementInput = {
  id: string;
  paraphrase: string;
  lean_declaration?: string;
  self_evident?: { justification_ids: string[]; denial_statement_id?: string };
};

export type CorpusClaimInput = {
  id: string;
  label?: string;
  legacy_id?: string;
  statement_id: string;
  source_id: string;
  locator: string;
  interpretation: string;
  interpretation_of?: string;
  interpretation_group?: string;
  passage_id?: string;
};

export type CorpusSourceInput = { id: string; author: string; work: string };

export type CorpusInferenceInput = {
  id: string;
  label?: string;
  input_statement_ids: string[];
  output_statement_id: string;
  rule: string;
  meaning: string;
  assumption_statement_ids?: string[];
  discharged_statement_ids?: string[];
};

export type CorpusArgumentInput = {
  id: string;
  label?: string;
  premise_statement_ids: string[];
  conclusion_statement_id: string;
  inference_ids: string[];
  meaning: string;
};

export type CorpusResultInput = { id: string; label?: string; argument_id: string };

export type CorpusRelationInput = {
  id: string;
  subject_kind: string;
  subject_id: string;
  predicate: string;
  object_kind: string;
  object_id: string;
  basis?: string;
  note?: string;
};

export type PropositionGraphInput = {
  statements: CorpusStatementInput[];
  claims: CorpusClaimInput[];
  sources: CorpusSourceInput[];
  inferences: CorpusInferenceInput[];
  arguments: CorpusArgumentInput[];
  results: CorpusResultInput[];
  relations: CorpusRelationInput[];
};

export type GraphClaim = {
  id: string;
  /** Display label; the id is an opaque uuid. */
  label?: string;
  sourceId: string;
  /** "Author, work" of its source, for display. */
  sourceLabel?: string;
  passageId?: string;
  locator: string;
  interpretation: string;
  reading?: string;
  interpretationOf?: string;
};

export type GraphStatement = {
  id: string;
  paraphrase: string;
  leanDeclaration?: string;
  namespace?: string;
  status: GraphStatus;
  established: boolean;
  closureReason?: ClosureReason;
  /** Its upward argument walk reaches the root (`reaching_root_statements` of `truth frontier`). */
  reachesRoot: boolean;
  /** Import area of its Lean namespace (scripts/root_imports.py); set by the /graph buckets. */
  area?: string;
  /** Lane owning that area (AGENTS.md, "Lanes"); set by the /graph buckets. */
  lane?: string;
  /** Open premise by the truth frontier rule. */
  frontier: boolean;
  /**
   * Depth of an open premise, as in `truth frontier` (#143, 2026-10-24):
   * "bare" when no claim states it and no `supports` relation points to it,
   * otherwise "supported" when only a `supports` relation or a bibliographic
   * claim points to it, and "stated" when a claim on a pinned source states it
   * (#987). Absent off the frontier.
   */
  frontierDepth?: FrontierDepth;
  /**
   * Closed by rule (d): the conclusion of a transcription result all of whose
   * premises are closed ("closed via transcription from closed premises").
   */
  closedViaTranscription?: { resultId: string; argumentId: string; premises: string[] };
  /** Refuted by a counted `refutes`: a verified argument whose premises are all established (#999). */
  refuted: boolean;
  selfEvidentJustification: string[];
  /** An actual corpus-recorded denial, not an arbitrary `alternative_to` rival. */
  denialStatementId?: string;
  /** Its self_evident marking with basis, criterion and disagreement (`floor` of `truth frontier`). */
  floor?: FloorEntry;
  tags: string[];
  claims: GraphClaim[];
  sourceIds: string[];
  premiseOf: string[];
  conclusionOf: string[];
  verifyingResultIds: string[];
  /** Arguments reached by repeatedly following the arguments that use it as a premise. */
  transitiveDependentArguments: number;
  stages: number[];
  clusters: Record<ClusterMode, string>;
};

export type GraphInference = {
  id: string;
  /** Display label; the id is an opaque uuid. */
  label?: string;
  inputs: string[];
  assumptions: string[];
  discharged: string[];
  output: string;
  rule: string;
  meaning: string;
  argumentIds: string[];
};

export type GraphArgument = {
  id: string;
  /** Display label; the id is an opaque uuid. Its results share it. */
  label?: string;
  meaning: string;
  premises: string[];
  conclusion: string;
  inferenceIds: string[];
  resultIds: string[];
  transcriptionResultIds: string[];
};

export type GraphRelation = {
  id: string;
  predicate: string;
  /** Visual endpoint of a recorded relation, not an inferred implication. */
  subject: string;
  object: string;
  /** The actual corpus record that makes this link inspectable. */
  originKind: "statement" | "claim" | "argument";
  originId: string;
  basis?: string;
  note?: string;
};

export type ClusterMode = "passage" | "source" | "namespace";

export type PropositionGraph = {
  statements: GraphStatement[];
  inferences: GraphInference[];
  arguments: GraphArgument[];
  relations: GraphRelation[];
  sources: CorpusSourceInput[];
  /** `default_target` of `truth frontier`: the root when present, otherwise the verified conclusion resting on the most statements. */
  defaultTarget: string | null;
  rootPresent: boolean;
  /** Stage conclusions of the root skeleton present in the corpus (`stages` of `truth frontier`). */
  stageConclusions: Array<{ stage: number; statementId: string }>;
};

/** Only an explicit corpus denial identifies a real logical opposite.
 * `alternative_to`, `attacks` and `refutes` are not synonymous with negation.
 */
export function recordedNegationPairs(graph: PropositionGraph): Array<[string, string]> {
  const present = new Set(graph.statements.map((statement) => statement.id));
  const pairs = new Map<string, [string, string]>();
  for (const statement of graph.statements) {
    const denial = statement.denialStatementId;
    if (!denial || denial === statement.id || !present.has(denial)) continue;
    const pair: [string, string] = statement.id < denial ? [statement.id, denial] : [denial, statement.id];
    pairs.set(pair.join("\0"), pair);
  }
  return [...pairs.values()].sort((a, b) => a[0].localeCompare(b[0]) || a[1].localeCompare(b[1]));
}

/** Research links influence navigation and layout, never premise closure. */
export function researchLinkedStatements(graph: PropositionGraph) {
  const linked = new Set<string>();
  for (const relation of graph.relations) {
    if (relation.subject === relation.object) continue;
    linked.add(relation.subject);
    linked.add(relation.object);
  }
  for (const [left, right] of recordedNegationPairs(graph)) {
    linked.add(left);
    linked.add(right);
  }
  return linked;
}

function push<K, V>(map: Map<K, V[]>, key: K, value: V) {
  const entries = map.get(key);
  if (entries) {
    entries.push(value);
  } else {
    map.set(key, [value]);
  }
}

export function leanNamespace(declaration: string | undefined) {
  if (!declaration || !declaration.includes(".")) {
    return undefined;
  }
  return declaration.split(".").slice(0, -1).join(".");
}

/**
 * Reading label of a claim that takes part in an interpretation pair or group.
 * The authored reading letter survives only in a migrated claim's frozen legacy
 * alias (`…-A`, `…-B`); the opaque id carries none. Records without such an
 * alias are labelled by their role (base or alternative).
 */
function readingLabel(claim: CorpusClaimInput, interpretationTargets: Set<string>) {
  if (!claim.interpretation_of && !claim.interpretation_group && !interpretationTargets.has(claim.id)) {
    return undefined;
  }
  const suffix = claim.legacy_id ? /-([A-Z])$/.exec(claim.legacy_id)?.[1] : undefined;
  if (suffix) {
    return suffix;
  }
  return claim.interpretation_of ? "alternative" : "base";
}

export function buildPropositionGraph(input: PropositionGraphInput, report: FrontierReport): PropositionGraph {
  const statementIds = new Set(input.statements.map((statement) => statement.id));
  const sourceById = new Map(input.sources.map((source) => [source.id, source]));
  const transcription = new Set(Object.keys(report.transcription_results));

  const resultsByArgument = new Map<string, string[]>();
  for (const result of input.results) {
    push(resultsByArgument, result.argument_id, result.id);
  }

  const premiseOf = new Map<string, string[]>();
  const conclusionOf = new Map<string, string[]>();
  for (const argument of input.arguments) {
    for (const premise of new Set(argument.premise_statement_ids)) {
      push(premiseOf, premise, argument.id);
    }
    push(conclusionOf, argument.conclusion_statement_id, argument.id);
  }

  const argumentsByInference = new Map<string, string[]>();
  for (const argument of input.arguments) {
    for (const inferenceId of argument.inference_ids) {
      push(argumentsByInference, inferenceId, argument.id);
    }
  }
  // Premise-program relations (#156); all optional.
  const alternativeSubjects = new Set<string>();
  const objectionSubjects = new Set<string>();
  const relations: GraphRelation[] = [];
  const claimStatementById = new Map(input.claims.map((claim) => [claim.id, claim.statement_id]));
  const argumentConclusionById = new Map(input.arguments.map((argument) => [argument.id, argument.conclusion_statement_id]));
  for (const relation of input.relations) {
    // Role tags only; statuses and refutations come from the report.
    if (relation.predicate === "alternative_to") {
      alternativeSubjects.add(relation.subject_id);
    } else if (relation.predicate === "attacks" && relation.subject_kind === "statement") {
      objectionSubjects.add(relation.subject_id);
    }
    // A claim's statement or an argument's conclusion locates a research link
    // among belief dots. The original claim/argument remains the authority;
    // this projection cannot create an inference or establish a premise.
    const originKind = relation.subject_kind;
    let subject: string | undefined;
    if (originKind === "statement") {
      subject = relation.subject_id;
    } else if (originKind === "claim") {
      subject = claimStatementById.get(relation.subject_id);
    } else if (originKind === "argument") {
      subject = argumentConclusionById.get(relation.subject_id);
    }
    if (
      (originKind === "statement" || originKind === "claim" || originKind === "argument") &&
      relation.object_kind === "statement" &&
      subject && statementIds.has(subject) && statementIds.has(relation.object_id)
    ) {
      relations.push({
        id: relation.id,
        predicate: relation.predicate,
        subject,
        object: relation.object_id,
        originKind,
        originId: relation.subject_id,
        basis: relation.basis,
        note: relation.note,
      });
    }
  }

  // A refutation counts only when its argument is verified and its premises
  // are all closed (#391); the Python report decides which do.
  const refuted = new Set(report.refuted_statements);
  const floorById = new Map(report.floor.map((entry) => [entry.statement_id, entry]));
  const frontierById = new Map(report.items.map((item) => [item.statement_id, item]));
  const established = new Set(report.established_statements);
  const reachingRoot = new Set(report.reaching_root_statements ?? []);
  const closedViaTranscription = new Map(
    report.closed_via_transcription.map((item) => [
      item.statement_id,
      {
        resultId: item.result_id,
        argumentId: item.argument_id,
        premises: item.premise_statement_ids,
      },
    ]),
  );

  const interpretationTargets = new Set(
    input.claims.flatMap((claim) => (claim.interpretation_of ? [claim.interpretation_of] : [])),
  );
  const claimsByStatement = new Map<string, GraphClaim[]>();
  for (const claim of [...input.claims].sort((left, right) => left.id.localeCompare(right.id))) {
    push(claimsByStatement, claim.statement_id, {
      id: claim.id,
      ...(claim.label ? { label: claim.label } : {}),
      sourceId: claim.source_id,
      ...(sourceById.has(claim.source_id) ? { sourceLabel: `${sourceById.get(claim.source_id)!.author}, ${sourceById.get(claim.source_id)!.work}` } : {}),
      passageId: claim.passage_id,
      locator: claim.locator,
      interpretation: claim.interpretation,
      reading: readingLabel(claim, interpretationTargets),
      interpretationOf: claim.interpretation_of,
    });
  }

  const statements = input.statements.map((statement): GraphStatement => {
    const id = statement.id;
    const verifying = (conclusionOf.get(id) ?? []).flatMap((argumentId) => resultsByArgument.get(argumentId) ?? []);
    const frontier = frontierById.has(id);
    const status = report.statement_statuses[id];
    if (!status) {
      throw new Error(`truth frontier reports no status for ${id}`);
    }

    const claims = claimsByStatement.get(id) ?? [];
    const sourceIds = [...new Set(claims.map((claim) => claim.sourceId))].sort();
    const namespace = leanNamespace(statement.lean_declaration);
    const stages = report.statement_stages[id] ?? [];

    const frontierDepth = frontierById.get(id)?.depth;

    const tags = new Set<string>([`status:${status}`]);
    if (frontier) tags.add("frontier");
    if (frontierDepth) tags.add(`frontier:${frontierDepth}`);
    if (closedViaTranscription.has(id)) tags.add("closed:transcription-from-closed-premises");
    for (const sourceId of sourceIds) {
      tags.add(`source:${sourceId}`);
      const author = sourceById.get(sourceId)?.author;
      if (author) tags.add(`author:${author}`);
    }
    if (namespace) tags.add(`ns:${namespace}`);
    for (const stage of stages) tags.add(`stage:${stage}`);
    if (alternativeSubjects.has(id)) tags.add("role:alternative");
    if (objectionSubjects.has(id)) tags.add("role:objection");
    if (refuted.has(id)) tags.add("role:refuted");
    for (const claim of claims) {
      if (claim.reading) tags.add(`reading:${claim.reading}`);
    }

    const firstClaim = claims[0];
    const namespaceCluster = namespace ?? "(no Lean declaration)";
    return {
      id,
      paraphrase: statement.paraphrase,
      leanDeclaration: statement.lean_declaration,
      namespace,
      status,
      established: established.has(id),
      reachesRoot: reachingRoot.has(id),
      closureReason: report.closed_statements[id],
      frontier,
      frontierDepth,
      closedViaTranscription: closedViaTranscription.get(id),
      refuted: refuted.has(id),
      selfEvidentJustification: statement.self_evident?.justification_ids ?? [],
      denialStatementId: statement.self_evident?.denial_statement_id,
      floor: floorById.get(id),
      tags: [...tags].sort(),
      claims,
      sourceIds,
      premiseOf: premiseOf.get(id) ?? [],
      conclusionOf: conclusionOf.get(id) ?? [],
      verifyingResultIds: verifying,
      transitiveDependentArguments: report.premise_dependents[id]?.arguments.length ?? 0,
      stages,
      clusters: {
        passage: firstClaim ? (firstClaim.passageId ?? firstClaim.sourceId) : `derived · ${namespaceCluster}`,
        source: firstClaim ? firstClaim.sourceId : `derived · ${namespaceCluster}`,
        namespace: namespaceCluster,
      },
    };
  });

  const inferences = input.inferences.map((inference) => ({
    id: inference.id,
    ...(inference.label ? { label: inference.label } : {}),
    inputs: inference.input_statement_ids,
    assumptions: inference.assumption_statement_ids ?? [],
    discharged: inference.discharged_statement_ids ?? [],
    output: inference.output_statement_id,
    rule: inference.rule,
    meaning: inference.meaning,
    argumentIds: argumentsByInference.get(inference.id) ?? [],
  }));

  const graphArguments = input.arguments.map((argument) => {
    const resultIds = resultsByArgument.get(argument.id) ?? [];
    return {
      id: argument.id,
      ...(argument.label ? { label: argument.label } : {}),
      meaning: argument.meaning,
      premises: argument.premise_statement_ids,
      conclusion: argument.conclusion_statement_id,
      inferenceIds: argument.inference_ids,
      resultIds,
      transcriptionResultIds: resultIds.filter((resultId) => transcription.has(resultId)),
    };
  });

  return {
    statements,
    inferences,
    arguments: graphArguments,
    relations,
    sources: input.sources.map((source) => ({ id: source.id, author: source.author, work: source.work })),
    defaultTarget: report.default_target,
    rootPresent: report.root_known,
    stageConclusions: report.stages.map((entry) => ({ stage: entry.stage, statementId: entry.statement_id })),
  };
}
