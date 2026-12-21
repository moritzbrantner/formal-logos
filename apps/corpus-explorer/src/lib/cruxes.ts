import type { Corpus, CorpusRelation, ResearchComparisonCell } from "./corpus";
import { currentAssessment, record, stringList, type CurrentAssessment } from "./current-judgments";
import { GOD_EXISTS } from "./current-case";
import { excerpt } from "./excerpt";

/**
 * The crux map of the current research focus (owner direction, 2026-12-11).
 *
 * A crux is an open premise that the recorded routes to a stage conclusion
 * need. Which premises are open, which routes exist and which of them need a
 * premise come from `truth bottlenecks` (truth/README.md); the standings come
 * from `truth orphans --standings`; judgments, rivals and attempts are read
 * from the corpus records. This module only selects, joins and orders those
 * records for display. It adds no closure rule and ranks no philosophical
 * strength: the route counts describe shared dependency.
 */

/** The stage conclusions the page follows: God's existence and the bridges to the divine attributes. */
export const CRUX_STAGES = [
  { stage: 1, statementId: GOD_EXISTS, name: "God exists" },
  { stage: 2, statementId: "d5ac1620-1de5-5cd8-862e-cfdfd6d8b8a5", name: "the divine attributes" },
] as const;
/** How many cruxes get a full section, and how many further premises get one table row. */
export const CRUX_LIMIT = 10;
export const FURTHER_LIMIT = 30;
export const RECENT_LIMIT = 10;
/** Lean modules of the weight-free comparisons of accounts over a profile of criteria. */
export const DOMINANCE_MODULES = ["TruthCore.Logic.ParetoDominance.", "TruthCore.Logic.StoppingRuleDominance."] as const;
export const ATTEMPT_KINDS = ["derivation", "refutation", "reading", "countermodel", "source-search"] as const;

export type BottleneckPremise = {
  statement_id: string;
  label: string | null;
  support: string;
  consuming_arguments: number;
  conditional_derivation: boolean;
  stage_routes: Record<string, number>;
  stage_routes_using_it_in_some_proof: Record<string, number>;
  selected_stage_routes: number;
};
export type BottleneckReport = {
  root: string;
  stage_route_counts: Record<string, number>;
  premises: BottleneckPremise[];
};
function counts(value: unknown): value is Record<string, number> {
  return record(value) && Object.values(value).every((count) => typeof count === "number");
}
export function parseBottlenecks(value: unknown): BottleneckReport {
  if (!record(value) || typeof value.root !== "string" || !counts(value.stage_route_counts) || !Array.isArray(value.premises)) {
    throw new Error("Invalid bottleneck report");
  }
  for (const premise of value.premises as unknown[]) {
    if (!record(premise) || typeof premise.statement_id !== "string" || typeof premise.support !== "string"
      || typeof premise.consuming_arguments !== "number" || typeof premise.conditional_derivation !== "boolean"
      || !counts(premise.stage_routes) || !counts(premise.stage_routes_using_it_in_some_proof)
      || typeof premise.selected_stage_routes !== "number") {
      throw new Error("Invalid bottleneck premise");
    }
  }
  return value as BottleneckReport;
}

/** `truth orphans --standings`: one of the four standings per verified result, or unplaced or superseded. */
export type Standing = "established" | "conditionally_supported" | "connected_only" | "planned" | "unplaced" | "superseded";
export type ResultStandings = Record<string, {
  argument_id: string; conclusion_statement_id: string; provenance: string | null; standing: Standing; state: string;
}>;
export function parseStandings(value: unknown): ResultStandings {
  if (!record(value) || !record(value.results)) throw new Error("Invalid result standings report");
  for (const entry of Object.values(value.results)) {
    if (!record(entry) || typeof entry.argument_id !== "string" || typeof entry.conclusion_statement_id !== "string"
      || typeof entry.standing !== "string") {
      throw new Error("Invalid result standing");
    }
  }
  return value.results as ResultStandings;
}
export const STANDING_LABELS: Record<Standing, string> = {
  established: "established",
  conditionally_supported: "conditionally supported by a substantive derivation",
  connected_only: "connected only",
  planned: "planned",
  unplaced: "unplaced",
  superseded: "superseded",
};

/** An attempt record as stored in `corpus/attempts/` (docs/premise-dossiers.md). */
export type AttemptRecord = {
  id: string;
  label: string;
  date: string;
  kind: string;
  outcome: string;
  summary: string;
  statement_ids: string[];
  evidence: string[];
  blocker?: string;
  current_assessment?: CurrentAssessment;
  /** Earlier scoped assessments this attempt carried; the same fields, of which the page reads four. */
  assessment_history?: Array<{ date: string; statement_ids: string[]; scope: string; assessment: string }>;
  revisions?: Array<{ revision: string; kind: string; statement_ids: string[]; reason: string }>;
};
export function parseAttempt(value: unknown): AttemptRecord {
  if (!record(value) || typeof value.id !== "string" || typeof value.label !== "string" || typeof value.date !== "string"
    || typeof value.kind !== "string" || typeof value.outcome !== "string" || typeof value.summary !== "string"
    || !stringList(value.statement_ids) || !stringList(value.evidence)
    || (value.blocker !== undefined && typeof value.blocker !== "string")
    || (value.current_assessment !== undefined && !currentAssessment(value.current_assessment))) {
    throw new Error(`Invalid attempt record ${record(value) ? String(value.id) : ""}`);
  }
  for (const key of ["assessment_history", "revisions"] as const) {
    const entries = value[key];
    if (entries !== undefined && (!Array.isArray(entries) || !entries.every((entry: unknown) => record(entry) && stringList(entry.statement_ids)))) {
      throw new Error(`Invalid ${key} in attempt ${value.id}`);
    }
  }
  return value as AttemptRecord;
}

/** The first sentence of a recorded text, verbatim, for one-line rows; the full text stays in the section. */
export function headline(text: string, length = 150) {
  const flat = text.replace(/\s+/g, " ").trim();
  const sentence = /^.*?[.!?](?=\s|$)/.exec(flat)?.[0];
  return sentence && sentence.length <= length ? sentence : excerpt(flat, length);
}

export type Named = { id: string; label: string };
export type ChainHop = { argument: Named; standing: Standing | null; premise: Named };
/** One chain from a stage conclusion down to the crux; `routes` are the arguments for the conclusion that share it. */
export type Chain = { routes: Array<Named & { standing: Standing | null }>; hops: ChainHop[] };
export type StageGate = { stage: number; name: string; destination: Named; needs: number; uses: number; of: number; chains: Chain[] };
export type TimelineEntry = { date: string; kind: "current" | "earlier" | "revision"; attempt: Named; scope: string; text: string };
export type RivalEntry = { relationId: string; kind: string; subject: Named; href: string | null; note: string; refutedBy: Array<Named & { verified: boolean }> };
export type DiagnosticEntry = { relationId: string; subject: Named; href: string | null; note: string; standing: Standing | null };
export type ComparisonEntry = { resultId: string; rival: Named; sense: Named | null; cell: ResearchComparisonCell };
export type AngleAttempt = { id: string; label: string; date: string; outcome: string; issues: string[]; blocker?: string };
export type DominanceEntry = { statement: Named; profile: string; via: Array<{ kind: "attempt" | "relation" | "argument"; id: string; label: string }> };

export type Crux = {
  rank: number;
  statement: { id: string; label: string; paraphrase: string; lean_declaration?: string };
  senses: Array<{ id: string; term: string; label: string; definition: string }>;
  disambiguations: Named[];
  /** Routes of the followed stages that need the premise; the ordering key. */
  gated: number;
  consumingArguments: number;
  depth: string;
  stages: StageGate[];
  /** Verified results that conclude the premise, with their standing. */
  derivations: Array<{ result: Named; argument: Named; standing: Standing; provenance: string | null }>;
  judgment: (CurrentAssessment & { attempt: Named }) | null;
  lastMoved: string | null;
  timeline: TimelineEntry[];
  alternatives: RivalEntry[];
  objections: RivalEntry[];
  diagnostics: DiagnosticEntry[];
  comparisons: ComparisonEntry[];
  angles: Array<{ kind: string; attempts: AngleAttempt[] }>;
  dominance: DominanceEntry[];
  nextTest: { text: string; date: string; attempt: Named } | null;
  /** What the records do not hold for this crux, in the page's own words. */
  missing: string[];
};
export type FurtherPremise = { statement: Named; gated: number; stages: Array<{ stage: number; needs: number; of: number }>; depth: string; lastMoved: string | null };
export type RecentJudgment = { date: string; attempt: Named; scope: string; headline: string; review: string; statements: Named[]; more: number; dominance: boolean };
export type CruxMap = {
  stages: Array<{ stage: number; name: string; destination: Named; routes: number }>;
  cruxes: Crux[];
  /** Premises after the last crux that gate as many routes as it does. */
  tiedAtCut: number;
  further: FurtherPremise[];
  furtherOmitted: number;
  recent: RecentJudgment[];
};

const ISSUE = /#\d+/g;
const byDateDesc = <T extends { date: string }>(a: T, b: T) => b.date.localeCompare(a.date);

export function cruxMap({ corpus, attempts, bottlenecks, standings }: {
  corpus: Corpus; attempts: AttemptRecord[]; bottlenecks: BottleneckReport; standings: ResultStandings;
}): CruxMap {
  const statements = new Map(corpus.statements.map((statement) => [statement.id, statement]));
  const argumentsById = new Map(corpus.arguments.map((argument) => [argument.id, argument]));
  const definitions = new Map(corpus.definitions.map((definition) => [definition.id, definition]));
  const disambiguations = new Map(corpus.disambiguations.map((entry) => [entry.id, entry]));
  const resultsById = new Map(corpus.results.map((result) => [result.id, result]));
  const named = (id: string): Named => {
    const entry = statements.get(id) ?? argumentsById.get(id) ?? resultsById.get(id);
    return { id, label: entry?.label ?? (entry && "paraphrase" in entry ? entry.paraphrase : undefined) ?? id };
  };
  const stages = CRUX_STAGES.map(({ stage, statementId, name }) => {
    if (!statements.has(statementId)) throw new Error(`Missing stage ${stage} conclusion ${statementId}`);
    return { stage, name, destination: named(statementId), routes: bottlenecks.stage_route_counts[String(stage)] ?? 0 };
  });

  // The best standing among an argument's results; chains pass only through
  // verified derivations, never through transcriptions or superseded records.
  const order: Standing[] = ["established", "conditionally_supported", "connected_only", "planned", "unplaced", "superseded"];
  const argumentStanding = new Map<string, Standing>();
  const substantive = new Set<string>();
  const derivationsOf = new Map<string, Crux["derivations"]>();
  for (const [resultId, entry] of Object.entries(standings)) {
    const best = argumentStanding.get(entry.argument_id);
    if (!best || order.indexOf(entry.standing) < order.indexOf(best)) argumentStanding.set(entry.argument_id, entry.standing);
    if (entry.standing === "superseded") continue;
    if (entry.provenance !== "transcription_self" && entry.provenance !== "restates_conclusion" && !resultsById.get(resultId)?.transcription) {
      substantive.add(entry.argument_id);
    }
    derivationsOf.set(entry.conclusion_statement_id, [...(derivationsOf.get(entry.conclusion_statement_id) ?? []),
      { result: named(resultId), argument: named(entry.argument_id), standing: entry.standing, provenance: entry.provenance }]);
  }
  const concluding = new Map<string, string[]>();
  for (const argument of corpus.arguments) {
    if (!substantive.has(argument.id)) continue;
    concluding.set(argument.conclusion_statement_id, [...(concluding.get(argument.conclusion_statement_id) ?? []), argument.id]);
  }
  for (const ids of concluding.values()) ids.sort();
  // For each argument that concludes a stage conclusion: the shortest way down
  // to every statement its premises rest on, as parent pointers.
  type Parent = { argumentId: string; conclusion: string | null };
  const descents = stages.map(({ destination }) => (concluding.get(destination.id) ?? []).map((routeId) => {
    const parents = new Map<string, Parent>();
    const queue: string[] = [];
    for (const premise of argumentsById.get(routeId)?.premise_statement_ids ?? []) {
      if (!parents.has(premise)) { parents.set(premise, { argumentId: routeId, conclusion: null }); queue.push(premise); }
    }
    for (let cursor = 0; cursor < queue.length; cursor += 1) {
      const statementId = queue[cursor];
      for (const argumentId of concluding.get(statementId) ?? []) {
        for (const premise of argumentsById.get(argumentId)?.premise_statement_ids ?? []) {
          if (!parents.has(premise) && premise !== destination.id) {
            parents.set(premise, { argumentId, conclusion: statementId });
            queue.push(premise);
          }
        }
      }
    }
    return { routeId, parents };
  }));
  const reach = new Set<string>(stages.map(({ destination }) => destination.id));
  for (const routes of descents) for (const { parents } of routes) for (const id of parents.keys()) reach.add(id);
  const chainsTo = (stageIndex: number, cruxId: string): Chain[] => {
    const groups = new Map<string, Chain>();
    for (const { routeId, parents } of descents[stageIndex]) {
      if (!parents.has(cruxId)) continue;
      const hops: ChainHop[] = [];
      for (let at: string | null = cruxId; at !== null;) {
        const parent: Parent = parents.get(at)!;
        hops.unshift({ argument: named(parent.argumentId), standing: argumentStanding.get(parent.argumentId) ?? null, premise: named(at) });
        at = parent.conclusion;
      }
      // Routes that enter at the same premise and descend alike share one chain.
      const key = [hops[0].premise.id, ...hops.slice(1).flatMap((hop) => [hop.argument.id, hop.premise.id])].join(">");
      const chain = groups.get(key) ?? { routes: [], hops };
      chain.routes.push({ ...named(routeId), standing: argumentStanding.get(routeId) ?? null });
      groups.set(key, chain);
    }
    return [...groups.values()].sort((a, b) => a.hops.length - b.hops.length || b.routes.length - a.routes.length
      || a.hops[0].premise.id.localeCompare(b.hops[0].premise.id));
  };

  const dominanceStatements = new Map(corpus.statements
    .filter((statement) => DOMINANCE_MODULES.some((module) => statement.lean_declaration?.startsWith(module)))
    .map((statement) => [statement.id, statement]));
  const dominanceArguments = new Map(corpus.arguments
    .filter((argument) => dominanceStatements.has(argument.conclusion_statement_id)).map((argument) => [argument.id, argument.conclusion_statement_id]));
  const dominanceResults = new Map(corpus.results
    .filter((result) => dominanceArguments.has(result.argument_id)).map((result) => [result.id, dominanceArguments.get(result.argument_id)!]));
  const dominanceOf = (id: string) => dominanceStatements.has(id) ? id : dominanceArguments.get(id) ?? dominanceResults.get(id);
  const attemptDominance = (attempt: AttemptRecord) =>
    [...new Set([...attempt.statement_ids, ...attempt.evidence].flatMap((id) => dominanceOf(id) ?? []))];

  const attemptsOn = new Map<string, AttemptRecord[]>();
  const timelines = new Map<string, TimelineEntry[]>();
  const currents = new Map<string, Array<CurrentAssessment & { attempt: Named }>>();
  const push = <T,>(map: Map<string, T[]>, key: string, value: T) => { map.set(key, [...(map.get(key) ?? []), value]); };
  for (const attempt of attempts) {
    const reference = { id: attempt.id, label: attempt.label };
    for (const id of new Set(attempt.statement_ids)) push(attemptsOn, id, attempt);
    if (attempt.current_assessment) {
      const current = attempt.current_assessment;
      for (const id of new Set(current.statement_ids)) {
        push(currents, id, { ...current, attempt: reference });
        push(timelines, id, { date: current.date, kind: "current", attempt: reference, scope: current.scope, text: current.assessment });
      }
    }
    for (const earlier of attempt.assessment_history ?? []) {
      for (const id of new Set(earlier.statement_ids)) {
        push(timelines, id, { date: earlier.date, kind: "earlier", attempt: reference, scope: earlier.scope, text: earlier.assessment });
      }
    }
    for (const revision of attempt.revisions ?? []) {
      for (const id of new Set(revision.statement_ids)) {
        // A revision carries no date of its own; it is filed under its attempt's date.
        push(timelines, id, { date: attempt.date, kind: "revision", attempt: reference, scope: `${revision.kind.replaceAll("_", " ")} · ${revision.revision}`, text: revision.reason });
      }
    }
  }
  const lastMoved = (id: string) => (timelines.get(id) ?? []).reduce<string | null>((latest, entry) =>
    latest === null || entry.date > latest ? entry.date : latest, null);

  const relationsOn = new Map<string, CorpusRelation[]>();
  for (const relation of corpus.relations) push(relationsOn, relation.object_id, relation);
  const subject = (relation: CorpusRelation): { subject: Named; href: string | null } => {
    const id = relation.subject_id;
    switch (relation.subject_kind) {
      case "statement": return { subject: named(id), href: `/statements/${id}` };
      case "result": return { subject: named(id), href: `/results/${id}` };
      case "argument": return { subject: named(id), href: `/arguments?a=${id}` };
      case "claim": return { subject: { id, label: corpus.claims.find((claim) => claim.id === id)?.label ?? id }, href: `/claims/${id}` };
      default: return { subject: { id, label: id }, href: null };
    }
  };
  const rival = (relation: CorpusRelation): RivalEntry => ({
    relationId: relation.id, kind: relation.subject_kind, ...subject(relation), note: relation.note ?? "",
    refutedBy: relation.subject_kind !== "statement" ? [] : (relationsOn.get(relation.subject_id) ?? [])
      .filter((entry) => entry.predicate === "refutes")
      .map((entry) => ({ ...named(entry.subject_id), verified: argumentStanding.has(entry.subject_id) })),
  });

  const ranked = bottlenecks.premises
    .map((premise, position) => ({ premise, position }))
    .filter(({ premise }) => premise.selected_stage_routes > 0)
    // The report's own order (arguments, then reach, then id) breaks ties.
    .sort((a, b) => b.premise.selected_stage_routes - a.premise.selected_stage_routes || a.position - b.position)
    .map(({ premise }) => premise);
  const gates = (premise: BottleneckPremise) => stages.map(({ stage, routes }) => ({
    stage, needs: premise.stage_routes[String(stage)] ?? 0, of: routes,
  }));

  const cruxes = ranked.slice(0, CRUX_LIMIT).map((premise, index): Crux => {
    const id = premise.statement_id;
    const statement = statements.get(id);
    if (!statement) throw new Error(`Bottleneck premise ${id} is not a corpus statement`);
    const stageGates = stages.map(({ stage, name, destination, routes }, stageIndex): StageGate => ({
      stage, name, destination, of: routes, needs: premise.stage_routes[String(stage)] ?? 0,
      uses: premise.stage_routes_using_it_in_some_proof[String(stage)] ?? 0, chains: chainsTo(stageIndex, id),
    }));
    const relations = relationsOn.get(id) ?? [];
    const own = [...(attemptsOn.get(id) ?? [])].sort(byDateDesc);
    const judgments = [...(currents.get(id) ?? [])].sort((a, b) => byDateDesc(a, b) || a.attempt.id.localeCompare(b.attempt.id));
    const judgment = judgments[0] ?? null;
    const timeline = [...(timelines.get(id) ?? [])].sort((a, b) => byDateDesc(a, b) || a.attempt.id.localeCompare(b.attempt.id));
    const alternatives = relations.filter((relation) => relation.predicate === "alternative_to").map(rival);
    const objections = relations.filter((relation) => relation.predicate === "attacks").map(rival);
    const diagnostics = relations.filter((relation) => relation.predicate === "tests").map((relation): DiagnosticEntry => ({
      relationId: relation.id, ...subject(relation), note: relation.note ?? "",
      standing: relation.subject_kind === "result" ? standings[relation.subject_id]?.standing ?? null : argumentStanding.get(relation.subject_id) ?? null,
    }));
    const comparisons = corpus.results.flatMap((result) => (result.research_comparisons ?? [])
      .filter((cell) => cell.target_statement_id === id || cell.rival_statement_id === id)
      .map((cell): ComparisonEntry => {
        const sense = definitions.get(cell.sense_definition_id);
        return { resultId: result.id, rival: named(cell.target_statement_id === id ? cell.rival_statement_id : cell.target_statement_id),
          sense: sense ? { id: sense.id, label: sense.label ?? sense.term } : null, cell };
      }));
    const angles = ATTEMPT_KINDS.map((kind) => ({
      kind, attempts: own.filter((attempt) => attempt.kind === kind).map((attempt): AngleAttempt => ({
        id: attempt.id, label: attempt.label, date: attempt.date, outcome: attempt.outcome,
        issues: [...new Set(attempt.label.match(ISSUE) ?? [])], blocker: attempt.blocker,
      })),
    }));
    const dominance = new Map<string, DominanceEntry>();
    const touch = (statementId: string, via: DominanceEntry["via"][number]) => {
      const entry = dominance.get(statementId) ?? { statement: named(statementId),
        profile: dominanceStatements.get(statementId)?.paraphrase ?? "", via: [] };
      entry.via.push(via);
      dominance.set(statementId, entry);
    };
    for (const attempt of own) {
      for (const statementId of attemptDominance(attempt)) touch(statementId, { kind: "attempt", id: attempt.id, label: attempt.label });
    }
    for (const relation of [...relations, ...corpus.relations.filter((entry) => entry.subject_id === id)]) {
      const other = dominanceOf(relation.subject_id === id ? relation.object_id : relation.subject_id);
      if (other) touch(other, { kind: "relation", id: relation.id, label: relation.label ?? relation.predicate });
    }
    for (const argument of corpus.arguments) {
      if (!argument.premise_statement_ids.includes(id)) continue;
      for (const other of [argument.conclusion_statement_id, ...argument.premise_statement_ids]) {
        if (dominanceStatements.has(other)) touch(other, { kind: "argument", id: argument.id, label: argument.label ?? argument.id });
      }
    }
    const derivations = [...(derivationsOf.get(id) ?? [])].sort((a, b) => order.indexOf(a.standing) - order.indexOf(b.standing) || a.result.id.localeCompare(b.result.id));
    const nextTest = judgments.find((entry) => entry.next_test.trim());
    const untried = angles.filter((angle) => !angle.attempts.length).map((angle) => angle.kind);
    const missing = [
      !(statement.definition_ids ?? []).length ? "no sense definition is linked from the statement" : null,
      stageGates.every((gate) => !gate.chains.length) ? "no chain through recorded verified derivations reaches it from a stage conclusion" : null,
      !judgment ? "no scoped current assessment covers it" : null,
      judgment && judgment.review === "unreviewed" ? "its current assessment is unreviewed" : null,
      judgment && timeline.filter((entry) => entry.kind !== "revision").length < 2 ? "one assessment only, so no recorded change of judgment" : null,
      !alternatives.length ? "no rival statement (alternative_to)" : null,
      !objections.length ? "no objection (attacks)" : null,
      !comparisons.length ? "no checked sense or rival comparison" : null,
      !diagnostics.length ? "no diagnostic, control or countermodel result (tests)" : null,
      untried.length ? `no attempt of kind ${untried.join(", ")}` : null,
      !dominance.size ? "no criteria-profile (Pareto or stopping-rule dominance) comparison touches it" : null,
      !nextTest ? "no next test" : null,
    ].filter((entry): entry is string => entry !== null);
    return {
      rank: index + 1,
      statement: { id, label: statement.label ?? statement.paraphrase, paraphrase: statement.paraphrase, lean_declaration: statement.lean_declaration },
      senses: (statement.definition_ids ?? []).flatMap((definitionId) => {
        const definition = definitions.get(definitionId);
        return definition ? [{ id: definition.id, term: definition.term, label: definition.label ?? definition.term, definition: excerpt(definition.definition, 320) }] : [];
      }),
      disambiguations: (statement.disambiguation_ids ?? []).flatMap((entryId) => {
        const entry = disambiguations.get(entryId);
        return entry ? [{ id: entry.id, label: entry.label ?? entry.id }] : [];
      }),
      gated: premise.selected_stage_routes, consumingArguments: premise.consuming_arguments, depth: premise.support,
      stages: stageGates, derivations, judgment, lastMoved: lastMoved(id), timeline,
      alternatives, objections, diagnostics, comparisons, angles, dominance: [...dominance.values()],
      nextTest: nextTest ? { text: nextTest.next_test, date: nextTest.date, attempt: nextTest.attempt } : null,
      missing,
    };
  });

  const shown = new Set(cruxes.map((crux) => crux.statement.id));
  const cut = cruxes.at(-1)?.gated;
  const rest = ranked.slice(CRUX_LIMIT);
  const open = new Set(bottlenecks.premises.map((premise) => premise.statement_id));
  const recent = attempts
    .filter((attempt) => attempt.current_assessment
      && !attempt.current_assessment.statement_ids.some((id) => shown.has(id))
      && attempt.current_assessment.statement_ids.some((id) => reach.has(id) || open.has(id)))
    .sort((a, b) => b.current_assessment!.date.localeCompare(a.current_assessment!.date) || a.id.localeCompare(b.id))
    .slice(0, RECENT_LIMIT)
    .map((attempt): RecentJudgment => {
      const current = attempt.current_assessment!;
      // Open premises first: they are what a reader can follow to a dossier.
      const ids = [...current.statement_ids].sort((a, b) => Number(open.has(b)) - Number(open.has(a)));
      return { date: current.date, attempt: { id: attempt.id, label: attempt.label }, scope: current.scope,
        headline: headline(current.assessment), review: current.review, statements: ids.slice(0, 3).map(named),
        more: Math.max(0, ids.length - 3), dominance: attemptDominance(attempt).length > 0 };
    });
  return {
    stages, cruxes,
    tiedAtCut: cut === undefined ? 0 : rest.filter((premise) => premise.selected_stage_routes === cut).length,
    further: rest.slice(0, FURTHER_LIMIT).map((premise) => ({ statement: named(premise.statement_id), gated: premise.selected_stage_routes,
      stages: gates(premise), depth: premise.support, lastMoved: lastMoved(premise.statement_id) })),
    furtherOmitted: Math.max(0, rest.length - FURTHER_LIMIT),
    recent,
  };
}
