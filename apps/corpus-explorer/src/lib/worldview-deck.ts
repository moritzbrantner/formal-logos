import type { ForestTreeModel } from "./argument-forest";
import { exploreAssumptions, type AssumptionScenario } from "./argument-scenarios";

/**
 * The Worldview Explorer deck (#2220): which proposition to show next and what
 * a visitor's explicit choices make follow. Navigation and bookkeeping only:
 * nothing here ranks philosophical strength, establishes a premise, or adds an
 * inference rule beyond the recorded result-bearing arguments that
 * `exploreAssumptions` already walks.
 */

/** A recorded argument with at least one Lean result and ordinary premises. */
function applicable(argument: ForestTreeModel["arguments"][string]): boolean {
  return argument.resultIds.length > 0 && argument.premises.length > 0;
}

/**
 * Deck pool (owner answer #2220.Q1, option A): statements on routes that reach
 * the root which are premises of some applicable argument and the conclusion
 * of none. Intermediate conclusions are not cards: they arrive as
 * consequences. The root itself is never a card.
 */
export function deckPool(model: ForestTreeModel, reachesRoot: ReadonlySet<string>, root?: string): string[] {
  const premises = new Set<string>();
  const concluded = new Set<string>();
  for (const argument of Object.values(model.arguments)) {
    if (!applicable(argument)) { continue; }
    concluded.add(argument.conclusion);
    for (const premise of argument.premises) { premises.add(premise); }
  }
  return [...premises]
    .filter((id) => model.statements[id] && reachesRoot.has(id) && !concluded.has(id) && id !== root)
    .sort();
}

/**
 * Visitor readability of a statement's paraphrase (owner answer #2220.Q7).
 * The corpus has no field that marks research-note paraphrases, so this rule
 * uses their documented textual markers; it is a navigation filter, not a
 * judgment of the statement. A statement is held back from the deck when its
 * paraphrase
 * 1. opens with a research-note label: OPEN, Open, Analyst, Explicit open,
 *    Rival, Unattributed, Added premise, Transcription or Formal fact;
 * 2. carries an analyst-note marker anywhere: "analyst formulation",
 *    "attribution deferred", "not attributed", "open premise", "(navigation:"
 *    or a capitalised SAME; or
 * 3. contains a code identifier: a dotted Lean name (Profile.grounds), a sense
 *    tag (GOD_4), a camelCase name (casesOn) or a legacy record id
 *    (COGITO-ANCESTRY-CONTROLS).
 * Held-back statements return once they have visitor-facing summaries (#2328).
 */
const NOTE_START = /^(OPEN|Open|Analyst|Explicit open|Rival|Unattributed|Added premise|Transcription|Formal fact)\b/;
const NOTE_MARKER = /analyst formulation|attribution deferred|not attributed|open premise|\(navigation:|\bSAME\b/i;
const CODE_IDENTIFIER = /\b[A-Z][A-Za-z]+\.[a-z][A-Za-z]+\b|\b[A-Z][A-Z_]+_\d+\b|\b[a-z]+[A-Z][A-Za-z]*\b|\b[A-Z]{2,}(?:-[A-Z0-9]+){2,}\b/;

export type Readability = { readable: true } | { readable: false; reason: "note-label" | "note-marker" | "code-identifier" };

export function visitorReadability(paraphrase: string): Readability {
  const text = paraphrase.trim();
  if (NOTE_START.test(text)) { return { readable: false, reason: "note-label" }; }
  if (NOTE_MARKER.test(text)) { return { readable: false, reason: "note-marker" }; }
  if (CODE_IDENTIFIER.test(text)) { return { readable: false, reason: "code-identifier" }; }
  return { readable: true };
}

/**
 * A pure logic principle (owner answer #2220.Q8): a statement whose Lean
 * declaration lives in the TruthCore.Logic namespace (excluded middle,
 * non-contradiction) or the TruthCore.Modal namespace (frame conditions such
 * as "the chosen frame is Euclidean"). Such cards still appear, after the
 * substantive premises of the same tier.
 */
export function isLogicPrinciple(leanDeclaration: string | undefined): boolean {
  return Boolean(leanDeclaration && /^TruthCore\.(Logic|Modal)\./.test(leanDeclaration));
}

export type ConsequenceKind = "checked" | "candidate";

export type Consequence = {
  id: string;
  /**
   * `checked`: one Lean-checked result whose premises the visitor accepted
   * explicitly, all of them. `candidate`: reachable only by chaining recorded
   * arguments through matching statement IDs, which no single checked proof
   * covers (owner answer #2220.Q3: both are shown, labelled).
   */
  kind: ConsequenceKind;
  /** Argument ids that carry it: for `checked`, the fully accepted routes. */
  routes: string[];
};

/** Consequences of explicit choices; accepted and denied statements are never consequences. */
export function consequencesOf(model: ForestTreeModel, scenario: AssumptionScenario): Map<string, Consequence> {
  const out = new Map<string, Consequence>();
  for (const argument of Object.values(model.arguments)) {
    if (!applicable(argument)) { continue; }
    const target = argument.conclusion;
    if (scenario.accepted.has(target) || scenario.denied.has(target)) { continue; }
    if (!argument.premises.every((id) => scenario.accepted.has(id))) { continue; }
    const entry = out.get(target) ?? { id: target, kind: "checked" as const, routes: [] };
    if (!entry.routes.includes(argument.id)) { entry.routes.push(argument.id); }
    out.set(target, entry);
  }
  for (const [id, routes] of scenario.derived) {
    if (out.has(id) || scenario.accepted.has(id) || scenario.denied.has(id)) { continue; }
    out.set(id, { id, kind: "candidate", routes: [...routes] });
  }
  for (const entry of out.values()) { entry.routes.sort(); }
  return out;
}

export type ConsequenceDelta = {
  /** Newly following, or changed kind (candidate became checked, or the reverse). */
  added: Consequence[];
  /** Ids that no longer follow by any route. */
  retracted: string[];
};

/** Notification delta between two states; stable order, one entry per statement. */
export function consequenceDelta(
  before: ReadonlyMap<string, Consequence>,
  after: ReadonlyMap<string, Consequence>,
): ConsequenceDelta {
  const added = [...after.values()]
    .filter((entry) => before.get(entry.id)?.kind !== entry.kind)
    .sort((a, b) => Number(a.kind === "candidate") - Number(b.kind === "candidate") || a.id.localeCompare(b.id));
  const retracted = [...before.keys()].filter((id) => !after.has(id)).sort();
  return { added, retracted };
}

export type DeckChoices = { accepted: readonly string[]; denied: readonly string[] };

/** The full derived state for one profile. */
export function deckState(model: ForestTreeModel, choices: DeckChoices) {
  const scenario = exploreAssumptions(model, choices.accepted, choices.denied);
  return { scenario, consequences: consequencesOf(model, scenario) };
}

export type RecommendationTier = "completes-route" | "advances-route" | "entry-point" | "skipped";

export type Recommendation = {
  id: string;
  tier: RecommendationTier;
  /** Plain-language reason shown on the card; a navigation signal, not a score of truth. */
  reason: string;
  /** Applicable routes this answer would complete or advance. */
  routes: string[];
};

/**
 * Next card. Deterministic, goal-optional and identical for every visitor with
 * the same choices; no learned or outcome-seeking ranking. Order:
 * 1. a premise that is the last open premise of an applicable route,
 * 2. a premise of an applicable route that already has an accepted premise,
 * 3. entry points by the number of applicable routes that use them.
 * Within each tier deferred cards (logic principles) come last; then ties break
 * by statement id. Answered, implied and conflicting statements are
 * left out. Skipped cards come last, oldest skip first, so the deck never loops
 * on one card while unskipped ones remain.
 */
export function recommendNext(
  model: ForestTreeModel,
  pool: readonly string[],
  scenario: AssumptionScenario,
  skipped: readonly string[] = [],
  /** Cards ranked after the others within each tier (logic principles, #2220.Q8). */
  deferred: ReadonlySet<string> = new Set(),
): Recommendation | null {
  const settled = (id: string) => scenario.accepted.has(id) || scenario.denied.has(id) ||
    scenario.reachable.has(id) || scenario.conflicts.has(id);
  const open = pool.filter((id) => !settled(id));
  if (!open.length) { return null; }
  const completes = new Map<string, string[]>();
  const advances = new Map<string, string[]>();
  const uses = new Map<string, number>();
  for (const argument of Object.values(model.arguments)) {
    if (!applicable(argument)) { continue; }
    const premises = [...new Set(argument.premises)];
    for (const premise of premises) { uses.set(premise, (uses.get(premise) ?? 0) + 1); }
    if (premises.some((id) => scenario.denied.has(id))) { continue; }
    if (scenario.reachable.has(argument.conclusion) || scenario.denied.has(argument.conclusion)) { continue; }
    const missing = premises.filter((id) => !scenario.reachable.has(id));
    const satisfied = premises.length - missing.length;
    if (missing.length === 1 && premises.length > 1) {
      completes.set(missing[0], [...(completes.get(missing[0]) ?? []), argument.id]);
    } else if (satisfied > 0) {
      for (const id of missing) { advances.set(id, [...(advances.get(id) ?? []), argument.id]); }
    }
  }
  const skipRank = new Map(skipped.map((id, index) => [id, index]));
  const fresh = open.filter((id) => !skipRank.has(id));
  const later = (id: string) => Number(deferred.has(id));
  const byRoutes = (map: Map<string, string[]>) => (a: string, b: string) =>
    later(a) - later(b) ||
    (map.get(b)?.length ?? 0) - (map.get(a)?.length ?? 0) ||
    (uses.get(b) ?? 0) - (uses.get(a) ?? 0) || a.localeCompare(b);
  const plural = (n: number, word: string) => `${n} ${word}${n === 1 ? "" : "s"}`;

  const completing = fresh.filter((id) => completes.has(id)).sort(byRoutes(completes));
  if (completing.length) {
    const id = completing[0];
    const routes = [...completes.get(id)!].sort();
    return { id, tier: "completes-route", routes,
      reason: `Your answer completes ${plural(routes.length, "checked route")}: its other premises already follow from your choices.` };
  }
  const advancing = fresh.filter((id) => advances.has(id)).sort(byRoutes(advances));
  if (advancing.length) {
    const id = advancing[0];
    const routes = [...advances.get(id)!].sort();
    return { id, tier: "advances-route", routes,
      reason: `Shares ${plural(routes.length, "checked route")} with propositions you already accepted.` };
  }
  if (fresh.length) {
    const id = [...fresh].sort((a, b) => later(a) - later(b) || (uses.get(b) ?? 0) - (uses.get(a) ?? 0) || a.localeCompare(b))[0];
    return { id, tier: "entry-point", routes: [],
      reason: `A starting point: ${plural(uses.get(id) ?? 0, "checked route")} use it.` };
  }
  const id = [...open].sort((a, b) => skipRank.get(a)! - skipRank.get(b)!)[0];
  return { id, tier: "skipped", routes: [], reason: "You skipped this earlier; it is shown again because every other open card was skipped too." };
}
