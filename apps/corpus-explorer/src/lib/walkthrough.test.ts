import { describe, expect, test } from "bun:test";

import type { ForestTreeModel } from "./argument-forest";
import { exploreAssumptions } from "./argument-scenarios";
import { consequencesOf } from "./worldview-deck";
import {
  alternativeRoutes, bestStanding, conclusionStatus, EMPTY_REVIEW, guidedQueue, markSkipped, markViewed, matchesQuery, nextPremise, activeConflicts, decodeTrail, encodeTrail,
  personalState, readReviewHistory, reviewCoverage, routeStatus, sharedPremises, statementStanding, supportingRoutes,
  topicOf, writeReviewHistory,
} from "./walkthrough";

const statement = (id: string) => ({ id, paraphrase: `${id} paraphrase`, status: "open" as const,
  statusLabel: "Open premise", argumentIds: [], totalArguments: 0 });
const argument = (id: string, premises: string[], conclusion: string, transcriptionOnly = false, resultIds = [`R-${id}`]) =>
  ({ id, premises, conclusion, meaning: id, resultIds, transcriptionOnly });

// Two routes to G: R1 = A, B, C and R2 = A, D (A shared). E -> B supports a premise.
// A cycle: B -> X and X -> B. T is a transcription route E -> C.
const model: ForestTreeModel = {
  defaultGoal: "G",
  statements: Object.fromEntries(["A", "B", "C", "D", "E", "G", "X"].map((id) => [id, statement(id)])),
  arguments: Object.fromEntries([
    argument("R1", ["A", "B", "C"], "G"),
    argument("R2", ["A", "D"], "G"),
    argument("EB", ["E"], "B"),
    argument("BX", ["B"], "X"),
    argument("XB", ["X"], "B"),
    argument("T", ["E"], "C", true),
  ].map((entry) => [entry.id, entry])),
};

describe("standings", () => {
  test("established comes from the frontier, otherwise the best result standing, otherwise open", () => {
    const results = new Map([["B", ["connected_only", "conditionally_supported"] as const], ["C", ["planned", "unplaced"] as const],
      ["D", ["unplaced", "superseded"] as const]]);
    const established = new Set(["A"]);
    expect(statementStanding("A", established, results as never)).toBe("established");
    expect(statementStanding("B", established, results as never)).toBe("conditionally_supported");
    expect(statementStanding("C", established, results as never)).toBe("planned");
    expect(statementStanding("D", established, results as never)).toBe("open");
    expect(statementStanding("E", established, results as never)).toBe("open");
  });
  test("a result standing of established alone does not make a statement established", () => {
    expect(statementStanding("Z", new Set(), new Map([["Z", ["established"] as const]]) as never)).toBe("open");
    expect(bestStanding(["connected_only", "established"])).toBe("established");
  });
});

describe("review history", () => {
  test("viewing and skipping are recorded apart from decisions; old or unknown schemas start empty", () => {
    let history = markViewed(EMPTY_REVIEW, "A");
    history = markSkipped(history, "B");
    expect(history).toEqual({ viewed: ["A", "B"], skipped: ["B"] });
    expect(readReviewHistory(writeReviewHistory(history))).toEqual(history);
    expect(readReviewHistory(JSON.stringify({ viewed: ["A"] }))).toEqual(EMPTY_REVIEW);
    expect(readReviewHistory("not json")).toEqual(EMPTY_REVIEW);
    // A skip without a view is impossible: it is dropped rather than invented.
    expect(readReviewHistory(JSON.stringify({ version: 1, viewed: [], skipped: ["Q"] }))).toEqual(EMPTY_REVIEW);
  });
  test("personal state keeps review, explicit decision, derivation and conflict separate", () => {
    const scenario = exploreAssumptions(model, ["E"], ["X"]);
    const consequences = consequencesOf(model, scenario);
    const history = markViewed(EMPTY_REVIEW, "B");
    // B follows from E (EB, one checked result with E accepted) and was reviewed: both hold at once.
    expect(personalState("B", scenario, history, consequences))
      .toEqual({ decision: "none", implied: true, impliedKind: "checked", conflict: false, review: "viewed" });
    // X was rejected, yet B -> X reaches it: a conflict beside the explicit rejection.
    expect(personalState("X", scenario, history, consequences))
      .toEqual({ decision: "rejected", implied: false, impliedKind: null, conflict: true, review: "unviewed" });
    expect(personalState("E", scenario, history, consequences).decision).toBe("accepted");
  });
});

describe("route status and guided order", () => {
  test("accepted, following, missing, rejected and conflict premises", () => {
    expect(routeStatus(model, "R1", exploreAssumptions(model, ["A"], [])).status).toBe("open");
    expect(routeStatus(model, "R1", exploreAssumptions(model, ["A", "E"], [])).premises)
      .toEqual([{ id: "A", status: "accepted" }, { id: "B", status: "follows" }, { id: "C", status: "follows" }]);
    // B and C are only reached through EB and T: a candidate, not this route's checked result (Codex P2).
    expect(routeStatus(model, "R1", exploreAssumptions(model, ["A", "E"], [])).status).toBe("candidate");
    expect(routeStatus(model, "R1", exploreAssumptions(model, ["A", "B", "C"], [])).status).toBe("supported");
    expect(routeStatus(model, "R1", exploreAssumptions(model, ["A"], ["C"])).status).toBe("blocked");
    const conflict = routeStatus(model, "R1", exploreAssumptions(model, ["X"], ["B"]));
    expect(conflict.premises.find((entry) => entry.id === "B")?.status).toBe("conflict");
    expect(conflict.status).toBe("blocked");
  });
  test("the conclusion's status is conditional and never an endorsement", () => {
    expect(conclusionStatus(model, "R2", exploreAssumptions(model, ["A", "D"], [])).kind).toBe("checked-here");
    expect(conclusionStatus(model, "R1", exploreAssumptions(model, ["A", "D"], [])).kind).toBe("checked-elsewhere");
    expect(conclusionStatus(model, "R1", exploreAssumptions(model, ["A", "D"], ["G"])).kind).toBe("conflict");
    expect(conclusionStatus(model, "R1", exploreAssumptions(model, [], ["G"])).kind).toBe("rejected");
    expect(conclusionStatus(model, "R1", exploreAssumptions(model, ["A"], [])).kind).toBe("open");
  });
  test("a chained consequence is a candidate, as in the deck, never this route's checked result (Codex P2)", () => {
    // A -> B and B -> G; only A accepted: G is reached by chaining two results.
    const chain: ForestTreeModel = {
      defaultGoal: "G",
      statements: Object.fromEntries(["A", "B", "G"].map((id) => [id, statement(id)])),
      arguments: Object.fromEntries([argument("AB", ["A"], "B"), argument("BG", ["B"], "G")].map((entry) => [entry.id, entry])),
    };
    const scenario = exploreAssumptions(chain, ["A"], []);
    expect(consequencesOf(chain, scenario).get("G")?.kind).toBe("candidate");
    expect(routeStatus(chain, "BG", scenario).status).toBe("candidate");
    expect(conclusionStatus(chain, "BG", scenario).kind).toBe("candidate");
    expect(personalState("G", scenario, EMPTY_REVIEW, consequencesOf(chain, scenario)).impliedKind).toBe("candidate");
    // Accepting B explicitly makes BG's checked result apply.
    expect(conclusionStatus(chain, "BG", exploreAssumptions(chain, ["A", "B"], [])).kind).toBe("checked-here");
  });
  test("decided and implied premises are not re-prompted; skipped ones come last", () => {
    const scenario = exploreAssumptions(model, ["E"], []);
    // B and C follow from E (EB, T); only A is open.
    expect(guidedQueue(model, "R1", scenario, EMPTY_REVIEW)).toEqual(["A"]);
    const fresh = exploreAssumptions(model, [], []);
    expect(guidedQueue(model, "R1", fresh, markSkipped(EMPTY_REVIEW, "A"))).toEqual(["B", "C", "A"]);
    expect(guidedQueue(model, "R1", exploreAssumptions(model, [], ["A"]), EMPTY_REVIEW)).toEqual(["B", "C"]);
  });
  test("after an answer the next premise comes from the new state: an implied premise is not asked (Codex P2)", () => {
    // Direct premises A and B of P, and a checked route A -> B.
    const chained: ForestTreeModel = {
      defaultGoal: "G",
      statements: Object.fromEntries(["A", "B", "C", "G"].map((id) => [id, statement(id)])),
      arguments: Object.fromEntries([argument("P", ["A", "B", "C"], "G"), argument("AB", ["A"], "B")].map((entry) => [entry.id, entry])),
    };
    const before = exploreAssumptions(chained, [], []);
    expect(nextPremise(chained, "P", "A", before, EMPTY_REVIEW)).toBe("B");
    const after = exploreAssumptions(chained, ["A"], []);
    expect(nextPremise(chained, "P", "A", after, EMPTY_REVIEW)).toBe("C");
    expect(nextPremise(chained, "P", "C", exploreAssumptions(chained, ["A", "C"], []), EMPTY_REVIEW)).toBeNull();
    // Skipping wraps around to earlier open premises, skipped ones included.
    expect(nextPremise(chained, "P", "C", before, markSkipped(EMPTY_REVIEW, "C"))).toBe("A");
  });
  test("advancing keeps the queue's skipped-last priority (Codex P2)", () => {
    // Direct premises A, B, C; B was skipped elsewhere; A is now accepted: C comes before B.
    const three: ForestTreeModel = {
      defaultGoal: "G",
      statements: Object.fromEntries(["A", "B", "C", "G"].map((id) => [id, statement(id)])),
      arguments: { P: argument("P", ["A", "B", "C"], "G") },
    };
    const skippedB = markSkipped(EMPTY_REVIEW, "B");
    const after = exploreAssumptions(three, ["A"], []);
    expect(guidedQueue(three, "P", after, skippedB)).toEqual(["C", "B"]);
    expect(nextPremise(three, "P", "A", after, skippedB)).toBe("C");
    // Once C is answered too, the skipped B is offered again.
    expect(nextPremise(three, "P", "C", exploreAssumptions(three, ["A", "C"], []), skippedB)).toBe("B");
  });
  test("the trail keeps the view and premise to return to (Codex P2)", () => {
    const trail = [{ argument: "R1", view: "guide" as const, premise: "B" }, { argument: "R2", view: "summary" as const, premise: null }];
    expect(decodeTrail(encodeTrail(trail))).toEqual(trail);
    expect(decodeTrail("R1")).toEqual([{ argument: "R1", view: "guide", premise: null }]);
    expect(decodeTrail(null)).toEqual([]);
  });
  test("coverage counts review, decisions and implications of direct premises", () => {
    const scenario = exploreAssumptions(model, ["A", "E"], []);
    const history = markSkipped(markViewed(EMPTY_REVIEW, "A"), "C");
    expect(reviewCoverage(model, "R1", scenario, history)).toEqual({ total: 3, reviewed: 2, decided: 1, implied: 2 });
  });
});

describe("certified conflicts", () => {
  test("a completed certified set stays visible until a member is withdrawn, marked kept when retained (Codex P2)", () => {
    const core = { key: "case:1", caseId: "case", profile: "p", statementIds: ["A", "B"], resultIds: ["R"] };
    expect(activeConflicts(new Set(["A", "B", "C"]), [core], ["case:1+collision:X"])).toEqual([{ ...core, kept: true }]);
    expect(activeConflicts(new Set(["A", "B"]), [core], [])).toEqual([{ ...core, kept: false }]);
    expect(activeConflicts(new Set(["A"]), [core], ["case:1"])).toEqual([]);
  });
});

describe("alternatives, tree and catalogue", () => {
  test("an alternative route that omits the rejected premise is offered with its additional assumptions", () => {
    const [alternative] = alternativeRoutes(model, "R1", exploreAssumptions(model, ["A"], ["C"]));
    expect(alternative).toEqual({ id: "R2", additional: ["D"], rejected: [], omits: ["C"], shares: [], status: "open" });
    const [sharing] = alternativeRoutes(model, "R1", exploreAssumptions(model, [], ["A"]));
    expect(sharing.shares).toEqual(["A"]);
    expect(sharing.status).toBe("blocked");
  });
  test("a blocked alternative lists its own rejected premises and never reads as needing nothing (Codex P2)", () => {
    // R2 = A, D: A accepted, D rejected; R1 lists no rejected premise of its own.
    const [blocked] = alternativeRoutes(model, "R1", exploreAssumptions(model, ["A"], ["D"]));
    expect(blocked).toEqual({ id: "R2", additional: [], rejected: ["D"], omits: [], shares: [], status: "blocked" });
  });
  test("supporting routes list substantive routes before transcriptions; shared premises are counted", () => {
    expect(supportingRoutes(model, "B")).toEqual(["EB", "XB"]);
    expect(supportingRoutes(model, "C")).toEqual(["T"]);
    expect(sharedPremises(model).get("A")).toBe(2);
    expect(sharedPremises(model).has("D")).toBe(false);
  });
  test("search needs every token; topics are Lean module areas", () => {
    expect(matchesQuery("god esse", ["GOD exists", "from esse"])).toBe(true);
    expect(matchesQuery("god motion", ["GOD exists", "from esse"])).toBe(false);
    expect(matchesQuery("  ", ["anything"])).toBe(true);
    expect(topicOf("TruthCore.Results.Case.Stage.Solution")).toBe("Case");
    expect(topicOf("TruthCore.Causality.Foo")).toBe("Causality");
    expect(topicOf(undefined)).toBe("Other");
  });
});
