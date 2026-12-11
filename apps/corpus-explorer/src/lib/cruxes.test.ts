import { expect, test } from "bun:test";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

import { CruxMapView } from "../app/cruxes/content";
import type { Corpus, CorpusArgument } from "./corpus";
import { readAttempts } from "./cruxes-data";
import { CRUX_LIMIT, CRUX_STAGES, cruxMap, headline, parseAttempt, parseBottlenecks, parseStandings,
  type AttemptRecord, type BottleneckPremise, type ResultStandings, type Standing } from "./cruxes";

const [GOD, ATTRIBUTES] = CRUX_STAGES.map((stage) => stage.statementId);
const argument = (id: string, premises: string[], conclusion: string): CorpusArgument => ({
  id, label: `Argument ${id}`, premise_statement_ids: premises, conclusion_statement_id: conclusion, inference_ids: [], meaning: id,
});
const arguments_ = [
  argument("route-a", ["middle", "side"], GOD), argument("route-b", ["middle"], GOD), argument("route-c", ["crux"], GOD),
  argument("transcribed", ["crux"], GOD), argument("old", ["crux"], GOD),
  argument("lower", ["crux", "other"], "middle"), argument("attribute-route", [GOD, "bridge"], ATTRIBUTES),
  argument("dominance-argument", ["crux"], "dominance"),
];
const statements = [
  { id: GOD, paraphrase: "God exists." }, { id: ATTRIBUTES, paraphrase: "God has the attributes." },
  { id: "crux", label: "CRUX_1 holds", paraphrase: "The crux holds.", definition_ids: ["sense"], disambiguation_ids: ["fork"] },
  { id: "middle", paraphrase: "Middle." }, { id: "side", paraphrase: "Side." }, { id: "other", paraphrase: "Other." },
  { id: "bridge", paraphrase: "Bridge." }, { id: "rival", paraphrase: "The rival account." }, { id: "unrelated", paraphrase: "Unrelated." },
  { id: "dominance", paraphrase: "Profile: coverage, open questions, posits.", lean_declaration: "TruthCore.Logic.ParetoDominance.Certificate" },
];
const results = arguments_.map((entry) => ({
  id: `result-${entry.id}`, label: `Result ${entry.id}`, argument_id: entry.id, challenge_module: "Fixture", solution_module: "Fixture",
  theorem: entry.id, comparator_config: "fixture", status: "solution-present" as const, argument: entry, meaning: entry.id,
  ...(entry.id === "route-a" ? { research_comparisons: [{ target_statement_id: "crux", rival_statement_id: "rival", sense_definition_id: "sense",
    outcome: "unresolved" as const, conditions: "c", scope: "s", coverage: "c", exclusivity: "e", next_step: "Find the bridge.", gap: "The bridge is missing." }] } : {}),
}));
const corpus: Corpus = {
  statements, arguments: arguments_, results, claims: [], inferences: [], sources: [], passages: [], candidates: [],
  definitions: [{ id: "sense", term: "CRUX_1", definition: "The first sense of crux.", basis: "stipulative" }],
  disambiguations: [{ id: "fork", label: "Crux senses" } as Corpus["disambiguations"][number]],
  relations: [
    { id: "rel-alt", subject_kind: "statement", subject_id: "rival", predicate: "alternative_to", object_kind: "statement", object_id: "crux", note: "Pays with a brute fact." },
    { id: "rel-refutes", subject_kind: "argument", subject_id: "unverified-refutation", predicate: "refutes", object_kind: "statement", object_id: "rival" },
    { id: "rel-attack", subject_kind: "argument", subject_id: "route-b", predicate: "attacks", object_kind: "statement", object_id: "crux" },
    { id: "rel-test", subject_kind: "result", subject_id: "result-lower", predicate: "tests", object_kind: "statement", object_id: "crux", note: "Omission countermodel." },
  ],
};
const standing = (id: string, value: Standing, provenance: string | null = "substantive") => [`result-${id}`, {
  argument_id: id, conclusion_statement_id: arguments_.find((entry) => entry.id === id)!.conclusion_statement_id,
  provenance, standing: value, state: "reaching",
}] as const;
const standings: ResultStandings = Object.fromEntries([
  standing("route-a", "conditionally_supported"), standing("route-b", "conditionally_supported"), standing("route-c", "conditionally_supported"),
  standing("transcribed", "connected_only", "transcription_self"), standing("old", "superseded", null),
  standing("lower", "conditionally_supported"), standing("attribute-route", "conditionally_supported"),
  standing("dominance-argument", "planned", null),
]);
const premise = (id: string, stage1: number, stage2: number): BottleneckPremise => ({
  statement_id: id, label: id, support: "stated", consuming_arguments: 2, conditional_derivation: false,
  stage_routes: { ...(stage1 ? { "1": stage1 } : {}), ...(stage2 ? { "2": stage2 } : {}) },
  stage_routes_using_it_in_some_proof: { "1": 3 }, selected_stage_routes: stage1 + stage2,
});
const bottlenecks = { root: "root", stage_route_counts: { "1": 3, "2": 1 }, premises: [premise("other", 0, 0), premise("bridge", 0, 1), premise("crux", 3, 1), premise("side", 1, 0)] };
const assessed = (date: string, text: string, next: string) => ({
  date, statement_ids: ["crux"], scope: "The crux at its own scope", assessment: text, next_test: next, note: "docs/notes/n.md",
  review: "accepted_qualified" as const, publication: "merged" as const, reviewed_revision: "abc", evidence: "e", supersedes: "none",
});
const attempt = (id: string, fields: Partial<AttemptRecord>): AttemptRecord => ({
  id, label: `Attempt ${id} (#2145)`, date: "2026-11-01", kind: "derivation", outcome: "succeeded", summary: "s", statement_ids: ["crux"], evidence: [], ...fields,
});
const attempts = [
  attempt("first", { current_assessment: assessed("2026-11-10", "Light support. More text.", "Older test."),
    assessment_history: [{ date: "2026-11-02", statement_ids: ["crux"], scope: "s", assessment: "Open." }] }),
  attempt("second", { kind: "countermodel", outcome: "blocked", blocker: "No model found.", date: "2026-11-20",
    current_assessment: assessed("2026-11-20", "Parity. Both accounts pay.", "Test the price of the rival."), evidence: ["result-dominance-argument"] }),
  attempt("elsewhere", { statement_ids: ["middle"], current_assessment: { ...assessed("2026-12-01", "Middle is conditionally supported.", "n"), statement_ids: ["middle"] } }),
  attempt("off-route", { statement_ids: ["unrelated"], current_assessment: { ...assessed("2026-12-02", "Off route.", "n"), statement_ids: ["unrelated"] } }),
];
const view = cruxMap({ corpus, attempts, bottlenecks, standings });

test("orders open premises by the stage routes that need them and drops those no route needs", () => {
  expect(view.cruxes.map((crux) => [crux.statement.id, crux.gated])).toEqual([["crux", 4], ["bridge", 1], ["side", 1]]);
  expect(view.cruxes[0].stages.map((gate) => [gate.name, gate.needs, gate.of])).toEqual([["God exists", 3, 3], ["the divine attributes", 1, 1]]);
  expect(view.stages.map((stage) => stage.routes)).toEqual([3, 1]);
  expect(view.further).toEqual([]);
});

test("traces each route's shortest chain through verified derivations only and groups routes that descend alike", () => {
  const [toGod, toAttributes] = view.cruxes[0].stages;
  // route-c takes the crux directly; route-a and route-b share the descent through `middle`.
  expect(toGod.chains.map((chain) => [chain.routes.map((route) => route.id), chain.hops.map((hop) => hop.premise.id)]))
    .toEqual([[["route-c"], ["crux"]], [["route-a", "route-b"], ["middle", "crux"]]]);
  expect(toGod.chains[1].hops[1].argument.id).toBe("lower");
  // The transcription and the superseded argument are not chains.
  expect(toGod.chains.flatMap((chain) => chain.routes.map((route) => route.id))).not.toContain("transcribed");
  expect(toAttributes.chains.map((chain) => chain.hops.map((hop) => hop.premise.id))).toEqual([[GOD, "crux"]]);
});

test("reads judgment, rivals, angles and next test from the records and lists what is missing", () => {
  const [crux, bridge] = view.cruxes;
  expect(crux.judgment?.attempt.id).toBe("second");
  expect(crux.lastMoved).toBe("2026-11-20");
  expect(crux.timeline.map((entry) => [entry.date, entry.kind])).toEqual([["2026-11-20", "current"], ["2026-11-10", "current"], ["2026-11-02", "earlier"]]);
  expect(crux.nextTest?.text).toBe("Test the price of the rival.");
  expect(crux.alternatives.map((entry) => [entry.subject.id, entry.note, entry.refutedBy.map((item) => item.verified)])).toEqual([["rival", "Pays with a brute fact.", [false]]]);
  expect(crux.objections.map((entry) => entry.kind)).toEqual(["argument"]);
  expect(crux.comparisons.map((entry) => [entry.rival.id, entry.cell.outcome])).toEqual([["rival", "unresolved"]]);
  expect(crux.diagnostics.map((entry) => entry.note)).toEqual(["Omission countermodel."]);
  expect(crux.angles.map((angle) => [angle.kind, angle.attempts.map((entry) => entry.id)]))
    .toEqual([["derivation", ["first"]], ["refutation", []], ["reading", []], ["countermodel", ["second"]], ["source-search", []]]);
  expect(crux.angles[0].attempts[0].issues).toEqual(["#2145"]);
  // The dominance statement is reached through the attempt's evidence and through the argument that uses the crux.
  expect(crux.dominance.map((entry) => [entry.statement.id, entry.via.map((via) => via.kind)])).toEqual([["dominance", ["attempt", "argument"]]]);
  expect(crux.senses.map((sense) => sense.label)).toEqual(["CRUX_1"]);
  expect(crux.missing).toEqual(["no attempt of kind refutation, reading, source-search"]);
  expect(bridge.judgment).toBeNull();
  expect(bridge.missing).toContain("no scoped current assessment covers it");
  expect(bridge.missing).toContain("no next test");
  expect(bridge.missing).toContain("no sense definition is linked from the statement");
});

test("lists recent judgments on route statements outside the cruxes, never off-route ones", () => {
  expect(view.recent.map((entry) => entry.attempt.id)).toEqual(["elsewhere"]);
  expect(view.recent[0].headline).toBe("Middle is conditionally supported.");
});

test("cuts at the limit, counts ties at the cut and keeps the rest as rows", () => {
  const many = { ...bottlenecks, premises: Array.from({ length: CRUX_LIMIT + 3 }, (_, index) => premise(index < 2 ? ["crux", "side"][index] : `p${index}`, index === 0 ? 3 : 1, 0)) };
  const extra = { ...corpus, statements: [...statements, ...many.premises.slice(2).map((entry) => ({ id: entry.statement_id, paraphrase: entry.statement_id }))] };
  const cut = cruxMap({ corpus: extra, attempts, bottlenecks: many, standings });
  expect(cut.cruxes).toHaveLength(CRUX_LIMIT);
  expect(cut.tiedAtCut).toBe(3);
  expect(cut.further.map((entry) => entry.statement.id)).toEqual([`p${CRUX_LIMIT}`, `p${CRUX_LIMIT + 1}`, `p${CRUX_LIMIT + 2}`]);
});

test("headline quotes the first sentence and cuts a long one", () => {
  expect(headline("Parity.  The shared demand is derived.")).toBe("Parity.");
  expect(headline("See 3.5 above. Then more.")).toBe("See 3.5 above.");
  expect(headline("x".repeat(200), 20)).toBe(`${"x".repeat(20)}…`);
});

test("rejects malformed transport and attempt records", () => {
  expect(() => parseBottlenecks({ root: "r", stage_route_counts: {}, premises: [{ statement_id: "x" }] })).toThrow("Invalid bottleneck premise");
  expect(() => parseStandings({ results: { r: { argument_id: "a" } } })).toThrow("Invalid result standing");
  expect(() => parseAttempt({ id: "a" })).toThrow("Invalid attempt record a");
  expect(parseBottlenecks(bottlenecks).premises).toHaveLength(4);
});

test("every stored attempt record parses", () => {
  const stored = readAttempts();
  expect(stored.length).toBeGreaterThan(0);
  expect(stored.some((entry) => entry.current_assessment)).toBe(true);
});

test("the page states its definition, separates counts from warrant and says none recorded", () => {
  const html = renderToStaticMarkup(createElement(CruxMapView, { view }));
  expect(html).toContain("A crux is an open premise that every proof of a recorded route to a stage conclusion needs.");
  expect(html).toContain("not a measure of progress or of philosophical strength");
  expect(html).toContain("<strong>Judgment: </strong>Parity.");
  expect(html).toContain("Last entry 2026-11-20 · needed by 4 routes (God exists: 3 of 3 · the divine attributes: 1 of 1)");
  expect(html).toContain("Pays with a brute fact.");
  expect(html).toContain("<strong>refutation</strong>: none recorded.");
  expect(html).toContain("No scoped current assessment covers this premise.");
  expect(html).toContain("Profile: coverage, open questions, posits.");
  expect(html).toContain('href="/attempts/second"');
});
