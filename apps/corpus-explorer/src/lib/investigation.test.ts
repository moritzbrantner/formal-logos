import { expect, test } from "bun:test";
import {
  LEVEL_NAMES, meaningProblems, nextQuestions, problems, resolveRecord, tally, testsProved,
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
  ],
  statements: [{ id: "aaaa1111-0000", definition_ids: ["dddd1111-0000"] }, { id: "aaaa2222-0000", definition_ids: [] }],
  senses: [
    { definition_id: "dddd1111-0000", label: "TERM_1", lean_declaration: "T.Wrapper" },
    { definition_id: "dddd2222-0000", label: "TERM_2" },
  ],
  hasLean: (name) => ["T.Field", "T.Wrapper", "T.wrapper_iff"].includes(name),
};

test("a term is fixed only when the records and Lean agree", () => {
  const row = { term: "t", uses: [{ sense: "dddd1111", statements: ["aaaa1111"] }], challenged: false, note: "" };
  // Two Lean names for one sense need a theorem that relates them, and the theorem has to exist.
  expect(meaningProblems(row, facts)).toEqual(["TERM_1 and its definition name different Lean declarations and no theorem relates them"]);
  expect(meaningProblems({ ...row, lemma: "T.no_such" }, facts)).toEqual(["Lean has no theorem T.no_such"]);
  expect(meaningProblems({ ...row, lemma: "T.wrapper_iff" }, facts)).toEqual([]);
  expect(meaningProblems({ ...row, lemma: "T.wrapper_iff", uses: [{ sense: "dddd1111", statements: ["aaaa2222", "aaaa"] }] }, facts)).toEqual([
    "statement aaaa2222 does not link definition dddd1111",
    "aaaa names 2 statements",
  ]);
  expect(meaningProblems({ ...row, uses: [{ sense: "dddd2222", statements: [] }] }, facts)).toEqual([
    "definition dddd2222 names no Lean declaration",
    "TERM_2 names no Lean declaration",
    "no statement is listed for dddd2222",
  ]);
  expect(meaningProblems({ ...row, uses: [{ sense: "dddd3333", statements: ["aaaa1111"] }, { sense: "eeee", statements: [] }] }, facts)).toEqual([
    "Lean has no declaration T.Missing",
    "statement aaaa1111 does not link definition dddd3333",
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
    queue: [{ id: "q", question: "?", why: "", unblocks: ["missing"], source: "", tests: [{ name: "n", claim: "c", theorem: "T.no_such" }, { name: "m", claim: "c", theorem: "T.wrapper_iff" }] }],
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
  // Whether a basic term is fixed is read off the records and the Lean source; today all are.
  expect(data.meaning.flatMap((row) => meaningProblems(row, corpusFacts).map((problem) => `${row.term}: ${problem}`))).toEqual([]);
  const counts = tally(data, corpusFacts);
  expect(counts.meaningFixed).toBe(counts.meaningTotal);
  expect(counts.accepted + counts.blocked + counts.tied + counts.assumed + counts.queued).toBe(data.questions.length);
  // The level names shown on the pages are the ones the binding method defines.
  const method = parseMarkdown(getMethodText());
  const levels = method.find((block) => block.kind === "table" && plainText(block.head[0]) === "Level");
  expect(levels?.kind === "table" && levels.rows.map((row) => plainText(row[1]))).toEqual([...LEVEL_NAMES]);
});
