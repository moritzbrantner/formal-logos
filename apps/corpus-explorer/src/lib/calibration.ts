// The calibration set: questions with proved answers, the check results the
// author takes a correct application of docs/method.md to give, and the runs
// in which a worker answered them without the key. docs/calibration.json is
// the one record. Everything shown is computed from it: the verdict the
// recorded checks give, and how far each run agrees. The recorded checks are
// written to give the key, so nothing here can show the method wrong.

import { type Check, decision } from "./investigation";

export type CalibrationAnswer = { text: string; theorems: string[]; checks: Check[] };
export type CalibrationItem = {
  id: string;
  question: string;
  /** The index of the answer proved from what the question states and the listed bridges; null where neither answer follows. */
  key: number | null;
  why: string;
  trap?: string;
  /** The runs this item is no test of, each with the reason; an entry without `run` holds for every run. */
  unscored?: { run?: string; reason: string }[];
  answers: CalibrationAnswer[];
};
/** What one worker gave for one item without the key. */
export type RunItem = { id: string; verdict: number | null; decided: number | null; conditions: string[]; note?: string };
/** `sheet_text` is what the worker was given, `order` the answer index behind each letter, `raw` the worker's output. */
export type Run = { id: string; date: string; worker: string; sheet: string; items: RunItem[]; order?: Record<string, number[]>; sheet_text?: string; raw?: unknown };
export type Calibration = { note: string; items: CalibrationItem[]; runs: Run[] };

/**
 * What the recorded checks of an item give by the method's rule: the one
 * answer that every other answer loses to, the check that decides and the
 * bridges that are conditions of the verdict; `verdict: null` where no
 * answer is preferred.
 */
export function expected(item: CalibrationItem): { verdict: number | null; check?: number; bridges: string[] } {
  const winners = item.answers.flatMap((winner, at) => {
    const reads = item.answers.filter((other) => other !== winner).map((loser) => decision(winner, loser));
    if (!reads.length || reads.some((read) => read.check === undefined)) return [];
    const first = reads.reduce((a, b) => (b.check! < a.check! ? b : a));
    // A verdict that holds without the bridges of its first failure has none as a condition (method, Verdict).
    return [{ verdict: at, check: first.check, bridges: first.withoutBridges !== undefined ? [] : first.bridges ?? [] }];
  });
  return winners.length === 1 ? winners[0] : { verdict: null, bridges: [] };
}

/**
 * Where a run departs from what the recorded checks give; empty where it
 * agrees. It compares the answer preferred, the check, and whether any
 * condition is listed. It does not compare which conditions are listed.
 */
export function departures(item: CalibrationItem, given: RunItem | undefined): string[] {
  if (!given) return ["no answer given"];
  const want = expected(item);
  const name = (verdict: number | null) => (verdict === null ? "no decision" : `"${item.answers[verdict]?.text ?? verdict}"`);
  if (given.verdict !== want.verdict) return [`gave ${name(given.verdict)}; the checks give ${name(want.verdict)}`];
  if (want.verdict === null) return [];
  const found: string[] = [];
  if (given.decided !== want.check) found.push(`decided at check ${given.decided ?? "none"}; the checks first differ at check ${want.check}`);
  if (want.bridges.length && !given.conditions.length) found.push("listed no condition; the deciding failure needs bridges");
  if (!want.bridges.length && given.conditions.length) found.push("listed conditions; the deciding failure needs no bridge");
  return found;
}

/**
 * A run against the set. An item that lists the run under `unscored` is no
 * test of it and is left out of the count; `differs` still says whether the
 * run gave what the recorded checks give.
 */
export function runReport(data: Calibration, run: Run) {
  const rows = data.items.map((item) => {
    const given = run.items.find((entry) => entry.id === item.id);
    const unscored = (item.unscored ?? []).find((entry) => entry.run === undefined || entry.run === run.id)?.reason;
    return { item, given, unscored, departures: departures(item, given) };
  });
  const scored = rows.filter((row) => row.unscored === undefined);
  return { rows, agree: scored.filter((row) => !row.departures.length).length, of: scored.length };
}

/** Incoherences in the set itself. The test requires none. */
export function calibrationProblems(data: Calibration, hasLean: (name: string) => boolean): string[] {
  const found: string[] = [];
  const ids = new Set<string>();
  for (const item of data.items) {
    if (ids.has(item.id)) found.push(`${item.id} is listed twice`);
    ids.add(item.id);
    const want = expected(item);
    if (item.answers.length !== 2) found.push(`${item.id}: has ${item.answers.length} answers; the comparison is written for two`);
    if (want.verdict !== item.key) found.push(`${item.id}: the recorded checks give ${want.verdict ?? "no decision"} and the key is ${item.key ?? "no decision"}`);
    for (const entry of item.unscored ?? []) {
      if (!entry.reason.trim()) found.push(`${item.id}: an unscored entry gives no reason`);
      if (entry.run !== undefined && !data.runs.some((run) => run.id === entry.run)) found.push(`${item.id}: unscored for unknown run ${entry.run}`);
    }
    for (const answer of item.answers) {
      if (!answer.theorems.length) found.push(`${item.id}: "${answer.text}" cites no theorem`);
      for (const theorem of answer.theorems) if (!hasLean(theorem)) found.push(`${item.id}: Lean has no theorem ${theorem}`);
      if (answer.checks.some((check, at) => check.check !== at + 1 || check.check > 6)) found.push(`${item.id}: the checks of "${answer.text}" are not numbered from 1 in order`);
      for (const check of answer.checks) {
        if (!check.account.trim()) found.push(`${item.id}: check ${check.check} of "${answer.text}" gives no account`);
        if (check.bridges?.length && check.result !== "fail") found.push(`${item.id}: check ${check.check} of "${answer.text}" lists bridges and is not a fail`);
      }
    }
  }
  if (new Set(data.runs.map((run) => run.id)).size !== data.runs.length) found.push("two runs share an id");
  for (const run of data.runs) {
    for (const id of ids) {
      const entries = run.items.filter((given) => given.id === id).length;
      if (entries !== 1) found.push(`run ${run.id}: ${entries} entries for ${id}`);
    }
    for (const given of run.items) {
      if (given.decided !== null && !(Number.isInteger(given.decided) && given.decided >= 1 && given.decided <= 6)) found.push(`run ${run.id}: ${given.id} is decided at ${given.decided}, which is no check`);
      if (!ids.has(given.id)) found.push(`run ${run.id}: no item ${given.id}`);
      const item = data.items.find((entry) => entry.id === given.id);
      if (item && given.verdict !== null && !item.answers[given.verdict]) found.push(`run ${run.id}: ${given.id} has no answer ${given.verdict}`);
    }
  }
  return found;
}
