import type { ForestTreeModel } from "./argument-forest";
import type { AssumptionScenario } from "./argument-scenarios";
import { activeCertifiedCores, type CertifiedBeliefCore } from "./belief-conflicts";
import { consequencesOf, type Consequence, type ConsequenceKind } from "./worldview-deck";

/**
 * The argument walkthrough and premise tree (#2233): navigation and
 * bookkeeping over recorded arguments. Nothing here ranks philosophical
 * strength, establishes a premise or adds an inference rule; route status
 * reuses the scenario walk of `exploreAssumptions`, and every standing is read
 * from `truth frontier` and `truth orphans --standings` at build time.
 */

/**
 * A result's standing (AGENTS.md, "Placement is plumbing, not warrant"), as
 * `truth orphans --standings` reports it. `unplaced` and `superseded` are not
 * among the four standings.
 */
export type ResultStanding = "established" | "conditionally_supported" | "connected_only" | "planned" | "unplaced" | "superseded";

/**
 * A statement's standing in the walkthrough: established when the frontier
 * lists it as established; otherwise the best standing of a verified result
 * concluding it; otherwise `open` (no verified result concluding it has one of
 * the four standings). Report categories, not warrant.
 */
export type StatementStanding = "established" | "conditionally_supported" | "connected_only" | "planned" | "open";

const ORDER: ReadonlyArray<StatementStanding> = ["established", "conditionally_supported", "connected_only", "planned"];

export const STANDING_LABELS: Record<StatementStanding, string> = {
  established: "Established",
  conditionally_supported: "Conditionally supported by a substantive derivation",
  connected_only: "Connected only",
  planned: "Planned",
  open: "Open premise",
};

export const STANDING_EXPLANATIONS: Record<StatementStanding, string> = {
  established: "The frontier lists it as established: reached from self-evident or defended statements through verified results only.",
  conditionally_supported: "A verified non-transcription result concludes it and it reaches the root through verified non-transcription arguments (or the result supports a verified refutation of a recorded rival); the derivation's own premises may still be open.",
  connected_only: "Verified results connect it to the root, but none by a substantive derivation (for example transcriptions, restatements, loop-backs, routes through unverified records, diagnostics or rival placements); the connection carries no independent warrant.",
  planned: "A recorded connection plan on a result's conclusion names the missing bridge to a root-path statement; it is not yet connected.",
  open: "No verified result concluding it has one of the four standings: it is an open premise here.",
};

/** The best of several result standings; `open` when none counts. */
export function bestStanding(standings: Iterable<ResultStanding | StatementStanding>): StatementStanding {
  let best: StatementStanding = "open";
  for (const standing of standings) {
    const rank = ORDER.indexOf(standing as StatementStanding);
    if (rank >= 0 && (best === "open" || rank < ORDER.indexOf(best))) { best = ORDER[rank]; }
  }
  return best;
}

/** Statement standing from the frontier's established set and the results concluding it. */
export function statementStanding(
  id: string,
  established: ReadonlySet<string>,
  concludingResultStandings: ReadonlyMap<string, readonly ResultStanding[]>,
): StatementStanding {
  if (established.has(id)) { return "established"; }
  const standing = bestStanding((concludingResultStandings.get(id) ?? []).filter((entry) => entry !== "established"));
  return standing;
}

/** Review history, kept apart from belief: which propositions a visitor opened or skipped (#2233). */
export type ReviewHistory = { viewed: string[]; skipped: string[] };

export const REVIEW_STORAGE_KEY = "formal-logos:review-history:v1";
export const EMPTY_REVIEW: ReviewHistory = { viewed: [], skipped: [] };

/** Local storage is untrusted input; an older or unknown schema starts empty (no invented history). */
export function readReviewHistory(raw: string | null): ReviewHistory {
  if (!raw) { return EMPTY_REVIEW; }
  try {
    const value: unknown = JSON.parse(raw);
    if (!value || typeof value !== "object" || Array.isArray(value) || !("version" in value) || value.version !== 1) {
      return EMPTY_REVIEW;
    }
    const strings = (entry: unknown) => Array.isArray(entry)
      ? [...new Set(entry.filter((id): id is string => typeof id === "string"))].sort() : [];
    const record = value as { viewed?: unknown; skipped?: unknown };
    const viewed = strings(record.viewed);
    const skipped = strings(record.skipped).filter((id) => viewed.includes(id));
    return { viewed, skipped };
  } catch {
    return EMPTY_REVIEW;
  }
}

export function writeReviewHistory(history: ReviewHistory): string {
  return JSON.stringify({ version: 1, viewed: [...history.viewed].sort(), skipped: [...history.skipped].sort() });
}

/** Opening a proposition's review screen counts as viewing it; nothing else does. */
export function markViewed(history: ReviewHistory, id: string): ReviewHistory {
  return history.viewed.includes(id) ? history : { ...history, viewed: [...history.viewed, id].sort() };
}

/** A skip is a review without a decision; a later decision does not erase the skip. */
export function markSkipped(history: ReviewHistory, id: string): ReviewHistory {
  const viewed = markViewed(history, id);
  return viewed.skipped.includes(id) ? viewed : { ...viewed, skipped: [...viewed.skipped, id].sort() };
}

export type Decision = "accepted" | "rejected" | "none";

/**
 * A proposition's personal state. Review, explicit decision, derivation and
 * conflict are separate dimensions: a premise can be reviewed and implied, or
 * explicitly rejected while a route still reaches it.
 */
export type PersonalState = {
  decision: Decision;
  /** Reached from explicit accepts through recorded checked routes (not an explicit decision). */
  implied: boolean;
  /**
   * How it follows, by the deck's rule (`consequencesOf`): `checked` when one
   * Lean-checked result has all its premises explicitly accepted; `candidate`
   * when it is reached only by chaining recorded routes. Null unless implied.
   */
  impliedKind: ConsequenceKind | null;
  /** Explicitly rejected, yet reached from explicit accepts. */
  conflict: boolean;
  review: "unviewed" | "viewed" | "skipped";
};

export function personalState(
  id: string, scenario: AssumptionScenario, history: ReviewHistory, consequences: ReadonlyMap<string, Consequence>,
): PersonalState {
  const decision: Decision = scenario.accepted.has(id) ? "accepted" : scenario.denied.has(id) ? "rejected" : "none";
  const implied = decision !== "accepted" && scenario.derived.has(id);
  return {
    decision,
    implied,
    impliedKind: implied ? consequences.get(id)?.kind ?? "candidate" : null,
    conflict: scenario.conflicts.has(id),
    review: history.skipped.includes(id) ? "skipped" : history.viewed.includes(id) ? "viewed" : "unviewed",
  };
}

/** Plain-language label of a personal state. */
export function personalLabel(state: PersonalState): string {
  const parts: string[] = [];
  if (state.decision === "accepted") { parts.push("you accepted"); }
  else if (state.decision === "rejected") { parts.push("you rejected"); }
  else if (state.implied) {
    parts.push(state.impliedKind === "checked" ? "follows (checked) from your accepts" : "candidate — not checked: reached only by chaining routes");
  }
  else { parts.push("undecided"); }
  if (state.conflict) { parts.push("conflict: routes from your accepts reach it"); }
  if (state.review === "skipped") { parts.push("skipped"); }
  else if (state.review === "viewed") { parts.push("reviewed"); }
  else { parts.push("not yet reviewed"); }
  return parts.join(" · ");
}

/** `accepted`: explicitly accepted; `follows`: not accepted, but reached from the visitor's accepts. */
export type PremiseStatus = "accepted" | "follows" | "rejected" | "conflict" | "missing";

export type RouteStatus = {
  /**
   * `supported`: every premise is explicitly accepted, so this checked result
   * applies to the visitor's answers; `candidate`: every premise is accepted or
   * reached, but some only through other routes, so no single checked proof
   * covers the chain (the deck's "Candidate — not checked"); `blocked`: a
   * premise is rejected; `open` otherwise.
   */
  status: "supported" | "candidate" | "blocked" | "open";
  premises: Array<{ id: string; status: PremiseStatus }>;
};

/** Where one recorded route stands under the visitor's explicit answers and what follows from them. */
export function routeStatus(model: ForestTreeModel, argumentId: string, scenario: AssumptionScenario): RouteStatus {
  const argument = model.arguments[argumentId];
  const premises = [...new Set(argument?.premises ?? [])].map((id) => {
    const status: PremiseStatus = scenario.conflicts.has(id) ? "conflict"
      : scenario.denied.has(id) ? "rejected"
        : scenario.accepted.has(id) ? "accepted"
          : scenario.reachable.has(id) ? "follows" : "missing";
    return { id, status };
  });
  const status = premises.some((entry) => entry.status === "rejected" || entry.status === "conflict") ? "blocked"
    : premises.every((entry) => entry.status === "accepted") ? "supported"
      : premises.every((entry) => entry.status === "accepted" || entry.status === "follows") ? "candidate" : "open";
  return { status, premises };
}

export type ConclusionStatus =
  | { kind: "accepted" | "rejected" | "checked-here" | "checked-elsewhere" | "candidate" | "conflict" | "open" };

/**
 * The conclusion's conditional status for the visitor, by the deck's
 * consequence rule (`consequencesOf`), never a new one. `checked-here`: this
 * route's premises are all explicitly accepted, so its checked result applies;
 * `checked-elsewhere`: another single checked result has all its premises
 * accepted; `candidate`: reached only by chaining recorded routes, which no
 * single checked proof covers; `conflict`: the visitor rejected it, yet
 * accepted premises reach it. Never an endorsement.
 */
export function conclusionStatus(model: ForestTreeModel, argumentId: string, scenario: AssumptionScenario): ConclusionStatus {
  const argument = model.arguments[argumentId];
  if (!argument) { return { kind: "open" }; }
  const target = argument.conclusion;
  if (scenario.conflicts.has(target)) { return { kind: "conflict" }; }
  if (scenario.accepted.has(target)) { return { kind: "accepted" }; }
  if (scenario.denied.has(target)) { return { kind: "rejected" }; }
  const consequence = consequencesOf(model, scenario).get(target);
  if (consequence?.kind === "checked") { return { kind: consequence.routes.includes(argumentId) ? "checked-here" : "checked-elsewhere" }; }
  if (consequence) { return { kind: "candidate" }; }
  return { kind: "open" };
}

export type Alternative = {
  id: string;
  /** Its premises the visitor has not accepted and that do not follow: the additional assumptions. */
  additional: string[];
  /** Its own premises the visitor rejected (or rejected while accepted answers reach them): it is blocked until one is reversed. */
  rejected: string[];
  /** Premises of the selected route the visitor rejected that this route does not list directly. */
  omits: string[];
  /** Rejected premises it lists too. */
  shares: string[];
  status: RouteStatus["status"];
};

/**
 * Other recorded checked routes to the same conclusion. `omits` is a direct
 * omission only: whether a route depends on a rejected premise through the
 * support of its own premises is not determined here. Neither independence,
 * exhaustive coverage nor superior warrant is claimed.
 */
export function alternativeRoutes(model: ForestTreeModel, argumentId: string, scenario: AssumptionScenario): Alternative[] {
  const selected = model.arguments[argumentId];
  if (!selected) { return []; }
  const rejected = selected.premises.filter((id) => scenario.denied.has(id));
  return Object.values(model.arguments)
    .filter((argument) => argument.id !== argumentId && argument.conclusion === selected.conclusion &&
      argument.resultIds.length > 0 && argument.premises.length > 0)
    .map((argument) => {
      const premises = new Set(argument.premises);
      const route = routeStatus(model, argument.id, scenario);
      return {
        id: argument.id,
        additional: route.premises.filter((entry) => entry.status === "missing").map((entry) => entry.id),
        rejected: route.premises.filter((entry) => entry.status === "rejected" || entry.status === "conflict").map((entry) => entry.id),
        omits: rejected.filter((id) => !premises.has(id)),
        shares: rejected.filter((id) => premises.has(id)),
        status: route.status,
      };
    })
    .sort((a, b) => Number(a.status === "blocked") - Number(b.status === "blocked") ||
      b.omits.length - a.omits.length || a.additional.length - b.additional.length || a.id.localeCompare(b.id));
}

/**
 * Guided order through an argument's direct premises: undecided premises that
 * do not follow come first in recorded order, skipped ones after them; decided
 * and implied premises are not re-prompted but stay reachable.
 */
export function guidedQueue(model: ForestTreeModel, argumentId: string, scenario: AssumptionScenario, history: ReviewHistory): string[] {
  const premises = [...new Set(model.arguments[argumentId]?.premises ?? [])];
  const open = premises.filter((id) => !scenario.accepted.has(id) && !scenario.denied.has(id) && !scenario.reachable.has(id));
  return [...open.filter((id) => !history.skipped.includes(id)), ...open.filter((id) => history.skipped.includes(id))];
}

/**
 * The premise the guided walkthrough shows after answering or skipping
 * `from`: the next one in recorded order (wrapping) that is still in the
 * guided queue of the state *after* the answer, so a premise the answer made
 * follow is not asked. Null when none is left (the walkthrough then shows the summary).
 */
export function nextPremise(
  model: ForestTreeModel, argumentId: string, from: string, scenario: AssumptionScenario, history: ReviewHistory,
): string | null {
  const premises = [...new Set(model.arguments[argumentId]?.premises ?? [])];
  const queue = guidedQueue(model, argumentId, scenario, history);
  const position = premises.indexOf(from);
  const order = [...premises.slice(position + 1), ...premises.slice(0, Math.max(position, 0))];
  // Keep the queue's priority: every unskipped premise before any skipped one; within each, recorded order from `from`.
  const unskipped = new Set(queue.filter((id) => !history.skipped.includes(id)));
  const skipped = new Set(queue.filter((id) => history.skipped.includes(id)));
  return order.find((id) => id !== from && unskipped.has(id)) ?? order.find((id) => id !== from && skipped.has(id)) ?? null;
}

/**
 * One step of the walkthrough's trail: where the visitor was when they opened
 * another route (argument, view and the premise on screen), so returning
 * restores that place, not only the argument.
 */
export type TrailStop = { argument: string; view: "guide" | "tree" | "summary"; premise: string | null };

/** URL form `ARGUMENT~VIEW~PREMISE` (ids are uuids, so `~` and `,` never occur in them). */
export function encodeTrail(trail: readonly TrailStop[]): string {
  return trail.map((stop) => [stop.argument, stop.view, stop.premise ?? ""].join("~")).join(",");
}

export function decodeTrail(raw: string | null): TrailStop[] {
  return (raw ?? "").split(",").filter(Boolean).map((entry) => {
    const [argument, view, premise] = entry.split("~");
    return { argument, view: view === "tree" || view === "summary" ? view : "guide", premise: premise || null };
  });
}

/** Review coverage of an argument's direct premises: counts of coverage, never of truth or strength. */
export function reviewCoverage(model: ForestTreeModel, argumentId: string, scenario: AssumptionScenario, history: ReviewHistory) {
  const premises = [...new Set(model.arguments[argumentId]?.premises ?? [])];
  const states = premises.map((id) => ({
    review: history.skipped.includes(id) ? "skipped" : history.viewed.includes(id) ? "viewed" : "unviewed",
    decision: scenario.accepted.has(id) ? "accepted" : scenario.denied.has(id) ? "rejected" : "none",
    implied: !scenario.accepted.has(id) && scenario.derived.has(id),
  }));
  return {
    total: premises.length,
    reviewed: states.filter((state) => state.review !== "unviewed").length,
    decided: states.filter((state) => state.decision !== "none").length,
    implied: states.filter((state) => state.decision === "none" && state.implied).length,
  };
}

/**
 * Supporting checked routes of a statement in the premise tree (OR), each an
 * AND of premises. `cycle`: the statement is already an ancestor on this
 * branch, so the tree does not expand it again.
 */
export function supportingRoutes(model: ForestTreeModel, statementId: string): string[] {
  return Object.values(model.arguments)
    .filter((argument) => argument.conclusion === statementId && argument.resultIds.length > 0)
    .sort((a, b) => Number(a.transcriptionOnly) - Number(b.transcriptionOnly) ||
      a.premises.length - b.premises.length || a.id.localeCompare(b.id))
    .map((argument) => argument.id);
}

/** Statements used as premises by more than one catalogued route: shown as shared dependencies. */
export function sharedPremises(model: ForestTreeModel): Map<string, number> {
  const uses = new Map<string, number>();
  for (const argument of Object.values(model.arguments)) {
    for (const premise of new Set(argument.premises)) { uses.set(premise, (uses.get(premise) ?? 0) + 1); }
  }
  return new Map([...uses].filter(([, count]) => count > 1));
}

/** Catalogue search: exact id, then label/conclusion text; all tokens must match. */
export function matchesQuery(query: string, fields: readonly string[]): boolean {
  const tokens = query.trim().toLowerCase().split(/\s+/).filter(Boolean);
  if (!tokens.length) { return true; }
  const text = fields.join(" ").toLowerCase();
  return tokens.every((token) => text.includes(token));
}

/** Module area of a result's Lean solution module: the catalogue's topic (`TruthCore.Results.Case.X.Solution` → `Case`). */
export function topicOf(solutionModule: string | undefined): string {
  if (!solutionModule) { return "Other"; }
  const parts = solutionModule.split(".");
  const index = parts[1] === "Results" ? 2 : 1;
  return parts[index] ?? "Other";
}

/**
 * Certified incompatible sets the visitor's explicit accepts currently
 * complete (all members accepted, on any page), with whether the visitor chose
 * to keep it here or in the deck (`kept`: its key is among the retained keys).
 * Shown as a standing warning until a member is withdrawn (Codex P2, #2379).
 */
export function activeConflicts(
  accepted: ReadonlySet<string>, cores: readonly CertifiedBeliefCore[], retained: readonly string[],
): Array<CertifiedBeliefCore & { kept: boolean }> {
  const keys = new Set(retained.flatMap((entry) => entry.split("+")));
  return activeCertifiedCores(accepted, cores).map((core) => ({ ...core, kept: keys.has(core.key) }));
}
