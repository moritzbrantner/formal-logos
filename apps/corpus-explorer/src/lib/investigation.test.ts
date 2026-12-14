import { expect, test } from "bun:test";
import { LEVEL_NAMES, nextQuestions, problems, resolveRecord, tally, type Investigation, type RecordIndex } from "./investigation";
import { getInvestigation, getMethodText, getRecordIndex } from "./investigation-data";
import { parseMarkdown, plainText } from "./markdown";

const index: RecordIndex = {
  statements: [{ id: "aaaa1111-0000", label: "S" }, { id: "aaaa2222-0000", label: "T" }],
  results: [{ id: "bbbb1111-0000", label: "R" }],
  definitions: [],
  disambiguations: [],
};

test("a short id must name exactly one record", () => {
  expect(resolveRecord(index, "bbbb1111")).toMatchObject({ kind: "results", id: "bbbb1111-0000" });
  expect(resolveRecord(index, "aaaa")).toBe("aaaa names 2 records");
  expect(resolveRecord(index, "cccc")).toBe("cccc names no record");
});

test("incoherent data is reported", () => {
  const data: Investigation = {
    edition: { number: 1, date: "2026-12-14", bar: 1, note: "" },
    targets: [],
    queue: [{ id: "q", question: "?", why: "", unblocks: ["missing"], source: "" }],
    questions: [{
      id: "a", group: "floor", question: "?", status: "blocked",
      answers: [{ text: "x", records: ["cccc"], verdict: "accepted", level: 0 }],
    }],
    meaning: [], proved: [], landscape: [],
  };
  expect(problems(data, index)).toEqual([
    "queue item q unblocks unknown question missing",
    "cccc names no record",
    "a: status and answers disagree",
    "a is blocked and does not say what would reopen it",
    "a: accepted below level 1",
  ]);
});

test("the recorded investigation is coherent with the corpus and the method", () => {
  const data = getInvestigation();
  expect(problems(data, getRecordIndex())).toEqual([]);
  expect(nextQuestions(data).length).toBe(3);
  const counts = tally(data);
  expect(counts.accepted + counts.blocked + counts.tied + counts.assumed + counts.queued).toBe(data.questions.length);
  // The level names shown on the pages are the ones the binding method defines.
  const method = parseMarkdown(getMethodText());
  const levels = method.find((block) => block.kind === "table" && plainText(block.head[0]) === "Level");
  expect(levels?.kind === "table" && levels.rows.map((row) => plainText(row[1]))).toEqual([...LEVEL_NAMES]);
});
