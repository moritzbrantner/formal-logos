import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";

import { repositoryRoot, truthJson } from "./truth-cli";

/**
 * The Explorer's reading of `truth territory --json` (#512, #1564). The
 * projection is authoritative (`truth::territory`): this module only checks
 * its shape and groups it for display. It computes no position, status,
 * conflict or matrix value of its own and names no worldview.
 */

export type PositionStatus = "witnessed" | "not_known_inconsistent";
export type RowClassification = "split" | "common_ground_candidate" | "contested_uncertified" | "unwitnessed" | "outside_bound";
export type MatrixValue = "in" | "out" | "undetermined";

export type TerritoryConflict = {
  kind: string;
  core_statement_ids: string[];
  statement_ids: string[];
  result_ids: string[];
  relation_id?: string;
};
export type TerritoryWitness = { id: string; kind: string };
export type StatingAuthor = { author: string; claim_ids: string[]; source_ids: string[]; statement_ids: string[]; covers_all: boolean };
export type TerritoryPosition = {
  id: string;
  status: PositionStatus;
  atom_ids: string[];
  entailed_statement_ids: string[];
  excluded_atom_ids: string[];
  witnesses: TerritoryWitness[];
  attested_by: string[];
  stating_authors: StatingAuthor[];
};
export type TerritoryComponent = {
  index: number;
  atom_ids: string[];
  conflicts: TerritoryConflict[];
  eliminated_atom_ids: string[];
  position_ids: string[];
  hitting_sets_truncated: boolean;
};
export type MatrixRow = {
  statement_id: string;
  classification: RowClassification;
  in_position_ids: string[];
  out_position_ids: string[];
  witnessed_in_position_ids?: string[];
  excluding_conflicts?: TerritoryConflict[];
  rivals: Array<{ statement_id: string; class: string }>;
  /** Authors with a claim stating this premise. */
  stating_authors: string[];
  routes: number;
  transitive_dependents: number;
};
export type TerritoryReport = {
  root: string;
  scope: string;
  input_identity: string;
  bounds: Record<string, string | number | boolean>;
  inputs: { certified_cores: number; entailment_result_ids: number; witnesses: number; seed_statement_ids: string[]; rival_statement_ids: string[] };
  classification_counts: Partial<Record<RowClassification, number>>;
  universe: string[];
  conflicts: TerritoryConflict[];
  components: TerritoryComponent[];
  positions: TerritoryPosition[];
  global_positions: { count: number; enumerated: number; truncated: boolean };
  matrix: MatrixRow[];
  territories: Array<{ statement_id: string; in_position_ids: string[]; out_position_ids: string[]; routes: number; transitive_dependents: number }>;
  common_ground_candidates: string[];
  defects: unknown[];
};

const STATUSES: readonly string[] = ["witnessed", "not_known_inconsistent"];
const CLASSIFICATIONS: readonly string[] = ["split", "common_ground_candidate", "contested_uncertified", "unwitnessed", "outside_bound"];

function record(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}
function strings(value: unknown): value is string[] {
  return Array.isArray(value) && value.every((item: unknown) => typeof item === "string");
}
function count(value: unknown): value is number {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0;
}
function conflict(value: unknown): value is TerritoryConflict {
  return record(value) && typeof value.kind === "string" && strings(value.core_statement_ids)
    && strings(value.statement_ids) && strings(value.result_ids)
    && (value.relation_id === undefined || typeof value.relation_id === "string");
}
function author(value: unknown): value is StatingAuthor {
  return record(value) && typeof value.author === "string" && strings(value.claim_ids)
    && strings(value.source_ids) && strings(value.statement_ids) && typeof value.covers_all === "boolean";
}
function position(value: unknown): value is TerritoryPosition {
  return record(value) && typeof value.id === "string" && typeof value.status === "string" && STATUSES.includes(value.status)
    && strings(value.atom_ids) && strings(value.entailed_statement_ids) && strings(value.excluded_atom_ids)
    && strings(value.attested_by) && Array.isArray(value.stating_authors) && value.stating_authors.every(author)
    && Array.isArray(value.witnesses) && value.witnesses.every((item: unknown) => record(item) && typeof item.id === "string" && typeof item.kind === "string")
    // The projection's own invariant: witnessed exactly when a witness is listed.
    && (value.status === "witnessed") === (value.witnesses.length > 0);
}
function component(value: unknown): value is TerritoryComponent {
  return record(value) && count(value.index) && strings(value.atom_ids) && Array.isArray(value.conflicts) && value.conflicts.every(conflict)
    && strings(value.eliminated_atom_ids) && strings(value.position_ids) && typeof value.hitting_sets_truncated === "boolean";
}
function row(value: unknown): value is MatrixRow {
  return record(value) && typeof value.statement_id === "string" && typeof value.classification === "string"
    && CLASSIFICATIONS.includes(value.classification) && strings(value.in_position_ids) && strings(value.out_position_ids)
    && (value.witnessed_in_position_ids === undefined || strings(value.witnessed_in_position_ids))
    && (value.excluding_conflicts === undefined || (Array.isArray(value.excluding_conflicts) && value.excluding_conflicts.every(conflict)))
    && Array.isArray(value.rivals) && value.rivals.every((item: unknown) => record(item) && typeof item.statement_id === "string" && typeof item.class === "string")
    && strings(value.stating_authors) && count(value.routes) && count(value.transitive_dependents);
}

/** Check the projection's shape; the Explorer never repairs or recomputes it. */
export function parseTerritoryReport(value: unknown): TerritoryReport {
  const valid = record(value) && typeof value.root === "string" && typeof value.scope === "string" && typeof value.input_identity === "string"
    && record(value.bounds) && Object.values(value.bounds).every((item) => ["string", "number", "boolean"].includes(typeof item))
    && record(value.inputs) && count(value.inputs.certified_cores) && count(value.inputs.entailment_result_ids) && count(value.inputs.witnesses)
    && strings(value.inputs.seed_statement_ids) && strings(value.inputs.rival_statement_ids)
    && record(value.classification_counts) && Object.entries(value.classification_counts).every(([key, item]) => CLASSIFICATIONS.includes(key) && count(item))
    && strings(value.universe) && Array.isArray(value.conflicts) && value.conflicts.every(conflict)
    && Array.isArray(value.components) && value.components.every(component)
    && Array.isArray(value.positions) && value.positions.every(position)
    && record(value.global_positions) && count(value.global_positions.count) && count(value.global_positions.enumerated)
    && typeof value.global_positions.truncated === "boolean"
    && Array.isArray(value.matrix) && value.matrix.every(row)
    && Array.isArray(value.territories) && value.territories.every((item: unknown) => record(item) && typeof item.statement_id === "string"
      && strings(item.in_position_ids) && strings(item.out_position_ids) && count(item.routes) && count(item.transitive_dependents))
    && strings(value.common_ground_candidates) && Array.isArray(value.defects);
  if (!valid) throw new Error("Invalid territory projection");
  return value as TerritoryReport;
}

/** The projection grouped for the territory page, in the projection's own order. */
export type TerritoryView = {
  positions: Record<PositionStatus, TerritoryPosition[]>;
  rows: Record<RowClassification, MatrixRow[]>;
  /** Components whose certified conflicts eliminate positions, the only source of `out` values. */
  conflictComponents: TerritoryComponent[];
  /** Matrix rows each position takes `in`, so a position lists its own commitments beyond its atoms. */
  inRows: Map<string, string[]>;
  truncations: string[];
};

export function territoryView(report: TerritoryReport): TerritoryView {
  const positions: TerritoryView["positions"] = { witnessed: [], not_known_inconsistent: [] };
  for (const item of report.positions) positions[item.status].push(item);
  const rows: TerritoryView["rows"] = { split: [], common_ground_candidate: [], contested_uncertified: [], unwitnessed: [], outside_bound: [] };
  const inRows = new Map<string, string[]>();
  for (const item of report.matrix) {
    rows[item.classification].push(item);
    for (const id of item.in_position_ids) inRows.set(id, [...(inRows.get(id) ?? []), item.statement_id]);
  }
  const truncations = Object.entries(report.bounds)
    .filter(([key, value]) => key.endsWith("_truncated") && value === true)
    .map(([key]) => key);
  if (report.global_positions.truncated) truncations.push("global_positions");
  if (report.components.some((item) => item.hitting_sets_truncated)) truncations.push("component hitting sets");
  return { positions, rows, conflictComponents: report.components.filter((item) => item.conflicts.length > 0), inRows, truncations };
}

let cached: TerritoryReport | undefined;

/** `truth territory --json` at the built revision, with the CLI's default bounds. */
export function getTerritoryReport(): TerritoryReport {
  cached ??= parseTerritoryReport(truthJson(["territory"]));
  return cached;
}

/** A registered model as a witness: its interpretation and where it is stated. */
export type WitnessModel = { id: string; label: string; vocabulary: string; lean_declaration: string; file: string };

let models: Map<string, WitnessModel> | undefined;

/** Registered models by ID (`corpus/models/`), to show which interpretation witnesses a position. */
export function witnessModels(): Map<string, WitnessModel> {
  if (!models) {
    models = new Map();
    const directory = path.join(repositoryRoot, "corpus", "models");
    for (const name of readdirSync(directory).filter((entry) => entry.endsWith(".json")).sort()) {
      const value: unknown = JSON.parse(readFileSync(path.join(directory, name), "utf8"));
      if (record(value) && typeof value.id === "string") {
        models.set(value.id, {
          id: value.id,
          label: typeof value.label === "string" ? value.label : value.id,
          vocabulary: typeof value.vocabulary === "string" ? value.vocabulary : "",
          lean_declaration: typeof value.lean_declaration === "string" ? value.lean_declaration : "",
          file: `corpus/models/${name}`,
        });
      }
    }
  }
  return models;
}
