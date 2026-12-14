import { expect, test } from "bun:test";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import {
  LEVEL_NAMES, meaningReport, nextQuestions, problems, resolveRecord, restatedReport, tally, testsProved,
  type Facts, type Investigation, type RecordIndex,
} from "./investigation";
import { getFacts, getInvestigation, getMethodText, getRecordIndex } from "./investigation-data";
import { parseMarkdown, plainText } from "./markdown";

const index: RecordIndex = {
  statements: [{ id: "aaaa1111-0000", label: "S" }, { id: "aaaa2222-0000", label: "T" }],
  results: [{ id: "bbbb1111-0000", label: "R" }],
  definitions: [],
  disambiguations: [],
};

const facts: Facts = {
  definitions: [
    { id: "dddd1111-0000", lean_declaration: "T.Field" },
    { id: "dddd2222-0000" },
    { id: "dddd3333-0000", lean_declaration: "T.Missing" },
    { id: "dddd4444-0000", lean_declaration: "T.Field" },
  ],
  statements: [
    { id: "aaaa1111-0000", definition_ids: ["dddd1111-0000"], lean_declaration: "T.UsesField" },
    { id: "aaaa2222-0000", definition_ids: ["dddd1111-0000"], lean_declaration: "T.OpenPredicate" },
    { id: "aaaa3333-0000", definition_ids: ["dddd1111-0000"], lean_declaration: "T.Unrelated" },
    { id: "aaaa4444-0000", definition_ids: [], lean_declaration: "T.Unreported" },
  ],
  senses: [
    { definition_id: "dddd1111-0000", label: "TERM_1", lean_declaration: "T.Field", tagged: ["T.OpenPredicate"] },
    { definition_id: "dddd2222-0000", label: "TERM_2", tagged: [] },
    { definition_id: "dddd4444-0000", label: "TERM_4", lean_declaration: "T.Wrapper", tagged: [] },
  ],
  hasLean: (name) => ["T.Field", "T.Wrapper"].includes(name),
  uses: (declaration) => ({ "T.UsesField": ["T.Field"], "T.OpenPredicate": [], "T.Unrelated": ["T.Other"] } as Record<string, string[]>)[declaration],
};

test("a term's state is read from what the Lean statements use", () => {
  const row = { term: "t", uses: [{ sense: "dddd1111", statements: ["aaaa1111"] }], challenged: false, note: "" };
  expect(meaningReport(row, facts)).toEqual({ state: "in Lean", missing: [], byTag: [] });
  // An open predicate counts only through an authored tag, and is reported as such.
  expect(meaningReport({ ...row, uses: [{ sense: "dddd1111", statements: ["aaaa1111", "aaaa2222"] }] }, facts))
    .toEqual({ state: "by tag", missing: [], byTag: ["aaaa2222"] });
  // A link alone fixes nothing.
  expect(meaningReport({ ...row, uses: [{ sense: "dddd1111", statements: ["aaaa3333"] }] }, facts).missing)
    .toEqual(["the Lean type of statement aaaa3333 does not use T.Field; only the record link says which sense is meant"]);
  // A hand-written caveat lowers the state and cannot be outweighed.
  expect(meaningReport({ ...row, caveats: ["a reviewer disagrees"] }, facts)).toEqual({ state: "open", missing: ["a reviewer disagrees"], byTag: [] });
  expect(meaningReport({ ...row, uses: [{ sense: "dddd1111", statements: ["aaaa4444", "aaaa"] }] }, facts).missing).toEqual([
    "statement aaaa4444 does not link definition dddd1111",
    "no Lean report on T.Unreported",
    "aaaa names 4 statements",
  ]);
  expect(meaningReport({ ...row, uses: [{ sense: "dddd2222", statements: [] }] }, facts).missing).toEqual([
    "definition dddd2222 names no Lean declaration",
    "TERM_2 names no Lean declaration",
    "no statement is listed for dddd2222",
  ]);
  expect(meaningReport({ ...row, uses: [{ sense: "dddd3333", statements: [] }, { sense: "dddd4444", statements: ["aaaa1111"] }, { sense: "eeee", statements: [] }] }, facts).missing).toEqual([
    "Lean has no declaration T.Missing",
    "no statement is listed for dddd3333",
    "TERM_4 names T.Wrapper, its definition names T.Field",
    "statement aaaa1111 does not link definition dddd4444",
    "eeee names 0 definitions",
  ]);
});

test("a short id must name exactly one record", () => {
  expect(resolveRecord(index, "bbbb1111")).toMatchObject({ kind: "results", id: "bbbb1111-0000" });
  expect(resolveRecord(index, "aaaa")).toBe("aaaa names 2 records");
  expect(resolveRecord(index, "cccc")).toBe("cccc names no record");
});

test("incoherent data is reported", () => {
  const data: Investigation = {
    edition: { number: 1, date: "2026-12-14", bar: 1, note: "" },
    targets: [],
    queue: [{ id: "q", question: "?", why: "", unblocks: ["missing"], source: "", tests: [{ name: "n", claim: "c", theorem: "T.no_such" }, { name: "m", claim: "c", theorem: "T.Wrapper" }] }],
    questions: [{
      id: "a", group: "floor", question: "?", status: "blocked",
      answers: [{ text: "x", records: ["cccc"], verdict: "accepted", level: 0 }],
    }],
    meaning: [],
    proved: [
      { text: "p", records: [], used_by: "a" },
      { text: "q", records: ["aaaa1111"], theorems: ["T.gone"], used_by: "a" },
    ],
    landscape: [],
  };
  expect(testsProved(data.queue[0])).toBe(2);
  expect(problems(data, index, facts)).toEqual([
    "queue item q unblocks unknown question missing",
    "cccc names no record",
    "queue item q: Lean has no theorem T.no_such",
    "\"p\" cites neither a result nor a theorem",
    "aaaa1111 is cited as a proof and is not a result",
    "Lean has no theorem T.gone",
    "a: status and answers disagree",
    "a is blocked and does not say what would reopen it",
    "a: accepted below level 1",
  ]);
});

test("the recorded investigation is coherent with the corpus and the method", () => {
  const data = getInvestigation();
  const corpusFacts = getFacts();
  expect(problems(data, getRecordIndex(), corpusFacts)).toEqual([]);
  expect(nextQuestions(data).length).toBe(3);
  // The state of each basic term is read off the records and Lean's report. The
  // numbers are not pinned: a repair or a new caveat moves them, and the pages follow.
  const states = data.meaning.map((row) => meaningReport(row, corpusFacts).state);
  const counts = tally(data, corpusFacts);
  expect(counts.meaningInLean).toBe(states.filter((state) => state === "in Lean").length);
  expect(counts.meaningInLean + counts.meaningByTag).toBeLessThanOrEqual(counts.meaningTotal);
  expect(counts.accepted + counts.blocked + counts.tied + counts.assumed + counts.queued).toBe(data.questions.length);
  // A term with declarations in the floor vocabulary is restated there, and Lean's
  // report bears the restatement out: each listed statement uses the sense's declaration.
  for (const row of data.meaning) {
    if (row.vocabulary?.length) expect([row.term, restatedReport(row, corpusFacts)]).toEqual([row.term, { state: "in Lean", missing: [], byTag: [] }]);
  }
  // The level names shown on the pages are the ones the binding method defines.
  const method = parseMarkdown(getMethodText());
  const levels = method.find((block) => block.kind === "table" && plainText(block.head[0]) === "Level");
  expect(levels?.kind === "table" && levels.rows.map((row) => plainText(row[1]))).toEqual([...LEVEL_NAMES]);
});

test("the record of each primitive of the floor vocabulary says what its Lean doc comment says", () => {
  const root = path.resolve(import.meta.dir, "../../../..");
  const lean = readFileSync(path.join(root, "TruthCore/Floor/Vocabulary.lean"), "utf8");
  const flat = (text: string) => text.replaceAll("`", "").replace(/\s+/g, " ").trim();
  const items = (text: string) => flat(text).split(";").map((item) => item.trim().replace(/\.$/, "")).filter(Boolean);
  const records = new Map<string, { formal_gap?: { meaning: string; examples: string[]; exclusions: string[]; open_obligations: string[] } }>();
  for (const file of readdirSync(path.join(root, "corpus/definitions")).filter((name) => name.endsWith(".json"))) {
    const record = JSON.parse(readFileSync(path.join(root, "corpus/definitions", file), "utf8"));
    if (record.lean_declaration?.startsWith("TruthCore.Floor.Vocabulary.")) records.set(record.lean_declaration.split(".").pop(), record);
  }
  const fields = [...lean.matchAll(/\/-- \*\*[^*]+\.\*\* ([^]*?)-\/\n  (\w+) :/g)];
  expect(fields.length).toBeGreaterThan(10);
  expect([...records.keys()].sort()).toEqual(fields.map((field) => field[2]).sort());
  const lower = (list: string[]) => list.map((item) => flat(item).replace(/\.$/, "").toLowerCase());
  for (const [, comment, name] of fields) {
    const [meaning, afterMeaning] = comment.split("Examples:");
    const [examples, afterExamples] = afterMeaning.split("Excludes:");
    const [exclusions, notAssumed] = afterExamples.split("Not assumed:");
    const gap = records.get(name)?.formal_gap;
    expect([name, gap?.meaning]).toEqual([name, flat(meaning)]);
    expect([name, lower(gap?.examples ?? [])]).toEqual([name, lower(items(examples))]);
    expect([name, lower(gap?.exclusions ?? [])]).toEqual([name, lower(items(exclusions))]);
    expect([name, lower(gap?.open_obligations ?? [])]).toEqual([name, lower(items(notAssumed).map((item) => `Not assumed: ${item}`))]);
  }
});
