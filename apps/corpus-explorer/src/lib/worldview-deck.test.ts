import { describe, expect, test } from "bun:test";

import type { ForestTreeModel } from "./argument-forest";
import { exploreAssumptions } from "./argument-scenarios";
import { consequenceDelta, consequencesOf, deckPool, deckState, isLogicPrinciple, newCollisions, recommendNext, visitorReadability } from "./worldview-deck";

const statement = (id: string) => ({ id, paraphrase: `${id} paraphrase`, status: "open" as const,
  statusLabel: "Open premise", argumentIds: [], totalArguments: 0 });
const argument = (id: string, premises: string[], conclusion: string, resultIds = [`R-${id}`]) =>
  ({ id, premises, conclusion, meaning: id, resultIds, transcriptionOnly: false });

// A, B -> C (checked route); C, D -> ROOT; E -> C (second route, OR);
// F -> G has no result (research link only); C -> H; H, A -> I (cycle-free chain).
const model: ForestTreeModel = {
  defaultGoal: "ROOT",
  statements: Object.fromEntries(["A", "B", "C", "D", "E", "F", "G", "H", "I", "ROOT", "OFF"].map((id) => [id, statement(id)])),
  arguments: Object.fromEntries([
    argument("AB", ["A", "B"], "C"),
    argument("CD", ["C", "D"], "ROOT"),
    argument("E1", ["E"], "C"),
    argument("FG", ["F"], "G", []),
    argument("CH", ["C"], "H"),
    argument("HA", ["H", "A"], "I"),
  ].map((entry) => [entry.id, entry])),
};
const reaches = new Set(["A", "B", "C", "D", "E", "H", "I", "ROOT", "F"]);

describe("deck pool", () => {
  test("keeps root-route premises of applicable routes, never their conclusions or the root", () => {
    expect(deckPool(model, reaches, "ROOT")).toEqual(["A", "B", "D", "E"]);
  });
  test("leaves out statements off the root routes and research-only premises", () => {
    const pool = deckPool(model, reaches, "ROOT");
    expect(pool).not.toContain("OFF");
    expect(pool).not.toContain("F");
  });
});

describe("consequences", () => {
  test("AND: a route fires only with every premise", () => {
    expect(deckState(model, { accepted: ["A"], denied: [] }).consequences.size).toBe(0);
    const both = deckState(model, { accepted: ["A", "B"], denied: [] }).consequences;
    expect(both.get("C")).toEqual({ id: "C", kind: "checked", routes: ["AB"], substantive: true });
  });
  test("multi-step consequences are candidates, not checked", () => {
    const { consequences } = deckState(model, { accepted: ["A", "B"], denied: [] });
    expect(consequences.get("H")?.kind).toBe("candidate");
    expect(consequences.get("I")?.kind).toBe("candidate");
  });
  test("OR: either route makes C checked, and both are listed", () => {
    expect(deckState(model, { accepted: ["E"], denied: [] }).consequences.get("C")?.routes).toEqual(["E1"]);
    expect(deckState(model, { accepted: ["A", "B", "E"], denied: [] }).consequences.get("C")?.routes).toEqual(["AB", "E1"]);
  });
  test("explicit choices are never consequences; a denial is not a derived negation", () => {
    const { consequences, scenario } = deckState(model, { accepted: ["A", "B", "C"], denied: ["D"] });
    expect(consequences.has("C")).toBe(false);
    expect(consequences.has("D")).toBe(false);
    expect(scenario.reachable.has("ROOT")).toBe(false);
  });
  test("a denied conclusion is a conflict, not a consequence, and does not propagate", () => {
    const { consequences, scenario } = deckState(model, { accepted: ["A", "B"], denied: ["C"] });
    expect(consequences.has("C")).toBe(false);
    expect(scenario.conflicts.get("C")).toEqual(["AB"]);
    expect(consequences.has("H")).toBe(false);
  });
  test("routes without a result never fire", () => {
    expect(deckState(model, { accepted: ["F"], denied: [] }).consequences.has("G")).toBe(false);
  });
});

describe("consequence delta", () => {
  test("reports new and kind-changed entries once, and retractions after withdrawal", () => {
    const before = deckState(model, { accepted: ["A", "B"], denied: [] }).consequences;
    const after = deckState(model, { accepted: ["A", "B", "C", "H"], denied: [] }).consequences;
    // Accepting C and H makes I checked (H, A accepted) and removes C/H as consequences.
    const delta = consequenceDelta(before, after);
    expect(delta.added.map((entry) => [entry.id, entry.kind])).toEqual([["I", "checked"]]);
    expect(delta.retracted).toEqual(["C", "H"]);
  });
  test("withdrawal keeps a consequence that another route still supports", () => {
    const both = deckState(model, { accepted: ["A", "B", "E"], denied: [] }).consequences;
    const withdrawn = deckState(model, { accepted: ["A", "E"], denied: [] }).consequences;
    expect(consequenceDelta(both, withdrawn)).toEqual({ added: [], downgraded: [], retracted: [] });
  });
  test("a checked consequence that becomes a candidate is a downgrade, not a new consequence", () => {
    // I is checked from H and A; withdrawing H leaves I reachable only through C -> H.
    const direct = deckState(model, { accepted: ["A", "B", "H"], denied: [] }).consequences;
    const chained = deckState(model, { accepted: ["A", "B"], denied: [] }).consequences;
    const delta = consequenceDelta(direct, chained);
    expect(delta.added.map((entry) => entry.id)).toEqual(["H"]);
    expect(delta.downgraded.map((entry) => entry.id)).toEqual(["I"]);
  });
  test("no delta between equal states (reload, browsing)", () => {
    const state = deckState(model, { accepted: ["A", "B"], denied: [] }).consequences;
    expect(consequenceDelta(state, new Map(state))).toEqual({ added: [], downgraded: [], retracted: [] });
  });
});

describe("recommendation", () => {
  const pool = deckPool(model, reaches, "ROOT");
  test("empty profile: entry point by route use, then id", () => {
    const next = recommendNext(model, pool, exploreAssumptions(model, [], []));
    expect(next).toMatchObject({ id: "A", tier: "entry-point" });
  });
  test("prefers the last open premise of a route", () => {
    const next = recommendNext(model, pool, exploreAssumptions(model, ["A"], []));
    expect(next).toMatchObject({ id: "B", tier: "completes-route", routes: ["AB"] });
  });
  test("a premise completing a route through a derived premise", () => {
    // E makes C and H follow, so A completes HA and D completes CD; A is used by more routes.
    const scenario = exploreAssumptions(model, ["E"], []);
    expect(recommendNext(model, pool, scenario)).toMatchObject({ id: "A", tier: "completes-route", routes: ["HA"] });
    expect(recommendNext(model, pool, scenario, ["A"])).toMatchObject({ id: "D", tier: "completes-route", routes: ["CD"] });
  });
  test("skips go last in skip order and never hide the deck", () => {
    const scenario = exploreAssumptions(model, [], []);
    expect(recommendNext(model, pool, scenario, ["A"])?.id).toBe("B");
    expect(recommendNext(model, pool, scenario, ["B", "A", "D", "E"])).toMatchObject({ id: "B", tier: "skipped" });
  });
  test("answered, implied and denied-route cards are not shown; empty when done", () => {
    const scenario = exploreAssumptions(model, ["A", "B", "D", "E"], []);
    expect(recommendNext(model, pool, scenario)).toBeNull();
    const denied = exploreAssumptions(model, ["A"], ["B"]);
    expect(recommendNext(model, pool, denied)?.id).not.toBe("B");
  });
  test("is deterministic", () => {
    const scenario = exploreAssumptions(model, ["A"], []);
    expect(recommendNext(model, pool, scenario)).toEqual(recommendNext(model, pool, scenario));
  });
});

test("consequencesOf ignores statements unknown to the model", () => {
  const scenario = exploreAssumptions(model, ["A", "B", "ZZZ"], []);
  expect([...consequencesOf(model, scenario).keys()].sort()).toEqual(["C", "H", "I"]);
});

describe("visitor readability (#2220.Q7)", () => {
  test("plain premises are readable", () => {
    expect(visitorReadability("No body moves anything without itself being moved in some respect.")).toEqual({ readable: true });
    expect(visitorReadability("What a thing attains always or for the most part, it does not attain by chance.").readable).toBe(true);
  });
  test("research-note labels, markers and code identifiers are held back", () => {
    expect(visitorReadability("OPEN interpretation bridge: in this profile …")).toEqual({ readable: false, reason: "note-label" });
    expect(visitorReadability("Open premise: every x …")).toEqual({ readable: false, reason: "note-label" });
    expect(visitorReadability("Analyst formulation of P2")).toEqual({ readable: false, reason: "note-label" });
    expect(visitorReadability("Whatever lives is more noble. Analyst formulation, open.")).toEqual({ readable: false, reason: "note-marker" });
    expect(visitorReadability("Nothing is in act (attribution deferred).")).toEqual({ readable: false, reason: "note-marker" });
    expect(visitorReadability("At the SAME world every x …")).toEqual({ readable: false, reason: "note-marker" });
    expect(visitorReadability("Every edge of Profile.grounds is actual.")).toEqual({ readable: false, reason: "code-identifier" });
    expect(visitorReadability("Whatever is GOD_4 is simple.")).toEqual({ readable: false, reason: "code-identifier" });
    expect(visitorReadability("The relation casesOn is total.")).toEqual({ readable: false, reason: "code-identifier" });
    expect(visitorReadability("Strictly weaker than the controls (COGITO-ANCESTRY-CONTROLS).")).toEqual({ readable: false, reason: "code-identifier" });
    expect(visitorReadability("Every x has a ground. An open premise, not attributed to any source.")).toEqual({ readable: false, reason: "note-marker" });
  });
  test("an ordinary word that merely starts with 'open' is not a label", () => {
    expect(visitorReadability("Openness to evidence is a virtue.").readable).toBe(true);
  });
});

describe("logic principles (#2220.Q8)", () => {
  test("are recognised by their Lean namespace", () => {
    expect(isLogicPrinciple("TruthCore.Logic.ExcludedMiddle")).toBe(true);
    expect(isLogicPrinciple("TruthCore.Modal.Euclidean")).toBe(true);
    expect(isLogicPrinciple("TruthCore.ModalFoo.X")).toBe(false);
    expect(isLogicPrinciple("TruthCore.Causality.Frame.CausesIn")).toBe(false);
    expect(isLogicPrinciple(undefined)).toBe(false);
  });
  test("rank after other cards of the same tier, but still appear", () => {
    const pool = deckPool(model, reaches, "ROOT");
    const scenario = exploreAssumptions(model, [], []);
    expect(recommendNext(model, pool, scenario, [], new Set(["A"]))?.id).toBe("B");
    expect(recommendNext(model, pool, scenario, ["B", "D", "E"], new Set(["A"]))?.id).toBe("A");
  });
});

describe("collisions", () => {
  test("trace a collision back to explicitly accepted premises through derived ones", () => {
    const current = exploreAssumptions(model, ["A"], ["I"]);
    const proposed = exploreAssumptions(model, ["A", "B"], ["I"]);
    // B makes C follow, C makes H follow, H and A reach the rejected I.
    expect(newCollisions(model, current, proposed)).toEqual([{ denied: "I", routes: ["HA"], premises: ["A", "B"], truncated: false }]);
  });
  test("existing collisions are not reported again", () => {
    const current = exploreAssumptions(model, ["A", "B"], ["I"]);
    expect(newCollisions(model, current, exploreAssumptions(model, ["A", "B", "D"], ["I"]))).toEqual([]);
  });
});

test("transcription-only routes are checked but not substantive", () => {
  const transcribed: ForestTreeModel = { ...model, arguments: { ...model.arguments,
    AB: { ...model.arguments.AB, transcriptionOnly: true } } };
  expect(deckState(transcribed, { accepted: ["A", "B"], denied: [] }).consequences.get("C"))
    .toEqual({ id: "C", kind: "checked", routes: ["AB"], substantive: false });
});
