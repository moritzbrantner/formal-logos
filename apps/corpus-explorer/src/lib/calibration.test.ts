import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import path from "node:path";

import { type Calibration, type CalibrationItem, calibrationProblems, departures, expected, runReport } from "./calibration";
import { leanIndex } from "./lean-source";

const data: Calibration = JSON.parse(readFileSync(path.resolve(process.cwd(), "../../docs/calibration.json"), "utf8"));

const check = (number: number, result: "pass" | "fail", bridges?: string[]) => ({ check: number, result, account: "x", bridges });
const item = (key: number | null, first: ReturnType<typeof check>[], second: ReturnType<typeof check>[]): CalibrationItem => ({
  id: "i", question: "?", key, why: "", answers: [{ text: "a", theorems: ["T.a"], checks: first }, { text: "b", theorems: ["T.b"], checks: second }],
});

test("the verdict of an item is read from its recorded checks", () => {
  expect(expected(item(0, [check(1, "pass")], [check(1, "fail")]))).toEqual({ verdict: 0, check: 1, bridges: [] });
  expect(expected(item(1, [check(1, "fail", ["b"])], [check(1, "pass")]))).toEqual({ verdict: 1, check: 1, bridges: ["b"] });
  // A later failure without a bridge: the verdict has no bridge as a condition.
  expect(expected(item(1, [check(1, "fail", ["b"]), check(2, "fail")], [check(1, "pass"), check(2, "pass")]))).toEqual({ verdict: 1, check: 1, bridges: [] });
  // Two answers that pass every check: the method gives no decision.
  expect(expected(item(null, [check(1, "pass")], [check(1, "pass")]))).toEqual({ verdict: null, bridges: [] });
});

test("a run departs when it decides otherwise, at another check, or without the conditions", () => {
  const plain = item(0, [check(1, "pass")], [check(1, "fail")]);
  const conditional = item(1, [check(1, "fail", ["b"])], [check(1, "pass")]);
  const open = item(null, [check(1, "pass")], [check(1, "pass")]);
  const given = (verdict: number | null, decided: number | null, conditions: string[] = []) => ({ id: "i", verdict, decided, conditions });
  expect(departures(plain, given(0, 1))).toEqual([]);
  expect(departures(plain, given(1, 1))).toEqual(['gave "b"; the checks give "a"']);
  expect(departures(plain, given(null, null))).toEqual(['gave no decision; the checks give "a"']);
  expect(departures(plain, given(0, 2, ["c"]))).toEqual(["decided at check 2; the checks first differ at check 1", "listed conditions; the deciding failure needs no bridge"]);
  expect(departures(conditional, given(1, 1))).toEqual(["listed no condition; the deciding failure needs bridges"]);
  expect(departures(conditional, given(1, 1, ["b"]))).toEqual([]);
  expect(departures(open, given(0, 5))).toEqual(['gave "a"; the checks give no decision']);
  expect(departures(open, given(null, null))).toEqual([]);
  expect(departures(open, undefined)).toEqual(["no answer given"]);
});

test("an item that names a run as unscored is left out of that run's count", () => {
  const plain = item(0, [check(1, "pass")], [check(1, "fail")]);
  const run = (id: string) => ({ id, date: "d", worker: "w", sheet: "s", items: [{ id: "i", verdict: 1, decided: 1, conditions: [] }] });
  const set = (unscored?: CalibrationItem["unscored"]): Calibration => ({ note: "", items: [{ ...plain, unscored }], runs: [run("r1"), run("r2")] });
  const count = (data: Calibration, at: number) => { const report = runReport(data, data.runs[at]); return [report.agree, report.of, report.rows[0].departures.length]; };
  expect(count(set(), 0)).toEqual([0, 1, 1]);
  // Unscored for the first run only: the departure is still shown and is not counted.
  expect(count(set([{ run: "r1", reason: "x" }]), 0)).toEqual([0, 0, 1]);
  expect(count(set([{ run: "r1", reason: "x" }]), 1)).toEqual([0, 1, 1]);
  // An entry without a run holds for every run.
  expect(count(set([{ reason: "x" }]), 1)).toEqual([0, 0, 1]);
});

test("an incoherent set is reported", () => {
  const wrong: Calibration = {
    note: "", runs: [{ id: "r", date: "d", worker: "w", sheet: "s", items: [{ id: "gone", verdict: 0, decided: 7, conditions: [] }, { id: "i", verdict: 2, decided: 1, conditions: [] }, { id: "i", verdict: 0, decided: 1, conditions: [] }] }],
    items: [{ ...item(1, [check(1, "pass")], [check(1, "fail")]), unscored: [{ run: "other", reason: "x" }, { reason: " " }], answers: [{ text: "a", theorems: [], checks: [check(1, "pass", ["b"])] }, { text: "b", theorems: ["T.gone"], checks: [check(1, "fail"), check(3, "pass")] }] }],
  };
  expect(calibrationProblems(wrong, (name) => name !== "T.gone")).toEqual([
    "i: the recorded checks give 0 and the key is 1",
    "i: unscored for unknown run other",
    "i: an unscored entry gives no reason",
    'i: "a" cites no theorem',
    'i: check 1 of "a" lists bridges and is not a fail',
    "i: Lean has no theorem T.gone",
    'i: the checks of "b" are not numbered from 1 in order',
    "run r: 2 entries for i",
    "run r: gone is decided at 7, which is no check",
    "run r: no item gone",
    "run r: i has no answer 2",
  ]);
});

test("the recorded calibration set is coherent: each key is what its checks give, and each theorem is in Lean", () => {
  const lean = leanIndex();
  expect(calibrationProblems(data, (name) => lean.has(name))).toEqual([]);
  expect(data.items.length).toBeGreaterThan(0);
  // The answer recorded for each item is the one behind the letter the worker gave.
  for (const run of data.runs) {
    const raw = run.raw as { items: { id: string; verdict: string }[] };
    for (const given of run.items) {
      const letter = raw.items.find((entry) => entry.id === given.id)?.verdict ?? "missing";
      expect([run.id, given.id, given.verdict]).toEqual([run.id, given.id, letter === "none" ? null : run.order?.[given.id]?.["AB".indexOf(letter)] ?? -1]);
    }
  }
  // A run keeps what the worker was given and what the worker returned.
  for (const run of data.runs) expect([run.id, Boolean(run.sheet_text?.trim()), run.raw !== undefined, Object.keys(run.order ?? {}).length]).toEqual([run.id, true, true, data.items.length]);
});
