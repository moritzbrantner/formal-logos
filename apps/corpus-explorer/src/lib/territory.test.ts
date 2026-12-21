import { expect, test } from "bun:test";

import { parseTerritoryReport, territoryView } from "./territory";

const conflict = { kind: "refutes", core_statement_ids: ["P", "Q"], statement_ids: ["P", "Q"], result_ids: ["R1"], relation_id: "REL" };
const author = { author: "A", claim_ids: ["C1"], source_ids: ["S1"], statement_ids: ["P"], covers_all: true };
const report = {
  root: "ROOT",
  scope: "registered only",
  input_identity: "fnv1a64:0",
  bounds: { max_atoms: 3, universe: "one round", universe_truncated: true, closure_truncated: false },
  inputs: { certified_cores: 1, entailment_result_ids: 0, witnesses: 1, seed_statement_ids: ["P", "Q", "Z"], rival_statement_ids: [] },
  classification_counts: { split: 2, unwitnessed: 1, outside_bound: 1 },
  universe: ["P", "Q", "U"],
  conflicts: [conflict],
  components: [
    { index: 0, atom_ids: ["P", "Q"], conflicts: [conflict], eliminated_atom_ids: [], position_ids: ["POS-1", "POS-2"], hitting_sets_truncated: false },
    { index: 1, atom_ids: ["U"], conflicts: [], eliminated_atom_ids: [], position_ids: ["POS-3"], hitting_sets_truncated: false },
  ],
  positions: [
    { id: "POS-1", status: "witnessed", atom_ids: ["P"], entailed_statement_ids: [], excluded_atom_ids: ["Q"], witnesses: [{ id: "M1", kind: "model" }], attested_by: ["A"], stating_authors: [author] },
    { id: "POS-2", status: "not_known_inconsistent", atom_ids: ["Q"], entailed_statement_ids: [], excluded_atom_ids: ["P"], witnesses: [], attested_by: [], stating_authors: [] },
    { id: "POS-3", status: "not_known_inconsistent", atom_ids: ["U"], entailed_statement_ids: [], excluded_atom_ids: [], witnesses: [], attested_by: [], stating_authors: [] },
  ],
  global_positions: { count: 2, enumerated: 2, truncated: false, positions: [] },
  matrix: [
    { statement_id: "P", classification: "split", in_position_ids: ["POS-1"], out_position_ids: ["POS-2"], witnessed_in_position_ids: ["POS-1"], excluding_conflicts: [conflict], rivals: [], stating_authors: ["A"], routes: 1, transitive_dependents: 4, cheapest_route_cost: null, values: {} },
    { statement_id: "Q", classification: "split", in_position_ids: ["POS-2"], out_position_ids: ["POS-1"], witnessed_in_position_ids: [], excluding_conflicts: [conflict], rivals: [], stating_authors: [], routes: 0, transitive_dependents: 2, cheapest_route_cost: null, values: {} },
    { statement_id: "U", classification: "unwitnessed", in_position_ids: ["POS-3"], out_position_ids: [], witnessed_in_position_ids: [], excluding_conflicts: [], rivals: [], stating_authors: [], routes: 0, transitive_dependents: 0, cheapest_route_cost: null, values: {} },
    { statement_id: "Z", classification: "outside_bound", in_position_ids: [], out_position_ids: [], rivals: [], stating_authors: [], routes: 0, transitive_dependents: 0, cheapest_route_cost: null, values: {} },
  ],
  territories: [{ statement_id: "P", in_position_ids: ["POS-1"], out_position_ids: ["POS-2"], routes: 1, transitive_dependents: 4 }],
  common_ground_candidates: [],
  defects: [],
};

test("the territory view groups the projection without recomputing it", () => {
  const view = territoryView(parseTerritoryReport(structuredClone(report)));
  expect(view.positions.witnessed.map((item) => item.id)).toEqual(["POS-1"]);
  expect(view.positions.not_known_inconsistent.map((item) => item.id)).toEqual(["POS-2", "POS-3"]);
  expect(view.rows.split.map((row) => row.statement_id)).toEqual(["P", "Q"]);
  expect(view.rows.unwitnessed.map((row) => row.statement_id)).toEqual(["U"]);
  expect(view.rows.outside_bound.map((row) => row.statement_id)).toEqual(["Z"]);
  expect(view.conflictComponents.map((item) => item.index)).toEqual([0]);
  expect(view.inRows.get("POS-2")).toEqual(["Q"]);
  expect(view.truncations).toEqual(["universe_truncated"]);
});

test("the territory parser rejects a malformed or self-contradictory projection", () => {
  expect(() => parseTerritoryReport({ ...report, positions: [{ ...report.positions[1], status: "consistent" }] })).toThrow();
  // A witnessed position without a witness, or an unwitnessed one with a witness, contradicts the projection.
  expect(() => parseTerritoryReport({ ...report, positions: [{ ...report.positions[0], witnesses: [] }] })).toThrow();
  expect(() => parseTerritoryReport({ ...report, positions: [{ ...report.positions[1], witnesses: [{ id: "M1", kind: "model" }] }] })).toThrow();
  expect(() => parseTerritoryReport({ ...report, matrix: [{ ...report.matrix[0], classification: "agreed" }] })).toThrow();
  expect(() => parseTerritoryReport({ ...report, classification_counts: { worldview: 1 } })).toThrow();
});
