import { expect, test } from "bun:test";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import {
  LEVEL_NAMES, decision, meaningReport, nextQuestions, problems, resolveRecord, tally, testsProved, vocabularyReport, vocabularyStanding,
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
  equivalents: () => [],
};

test("a floor statement counts as restated only through a recorded equivalence to a statement of the vocabulary", () => {
  const V = "TruthCore.Floor.Vocabulary.term";
  const own: Facts = {
    ...facts,
    definitions: [{ id: "dddd5555-0000", lean_declaration: V }, { id: "dddd1111-0000", lean_declaration: "T.Field" }],
    statements: [
      { id: "aaaa1111-0000", definition_ids: ["dddd1111-0000"], lean_declaration: "T.UsesField" },
      { id: "aaaa2222-0000", definition_ids: ["dddd1111-0000"], lean_declaration: "T.OpenPredicate" },
      { id: "bbbb1111-0000", definition_ids: ["dddd5555-0000"], lean_declaration: "TruthCore.Floor.New" },
      { id: "bbbb2222-0000", definition_ids: [], lean_declaration: "TruthCore.Floor.Unlinked" },
      { id: "bbbb3333-0000", definition_ids: ["dddd5555-0000"], lean_declaration: "TruthCore.Floor.Other" },
    ],
    senses: [{ definition_id: "dddd5555-0000", label: "TERM_5", lean_declaration: V, tagged: [] }],
    uses: (declaration) => ({ "TruthCore.Floor.New": [V], "TruthCore.Floor.Unlinked": [V], "TruthCore.Floor.Other": [], "T.UsesField": ["T.Field"] } as Record<string, string[]>)[declaration],
    equivalents: (id) => ({ "aaaa1111-0000": ["bbbb1111-0000"], "aaaa2222-0000": ["aaaa1111-0000"] } as Record<string, string[]>)[id] ?? [],
  };
  const row = { term: "t", uses: [{ sense: "dddd1111", statements: ["aaaa1111", "aaaa2222"] }], vocabulary: [V], challenged: false, note: "" };
  expect(vocabularyReport({ ...row, vocabulary: undefined }, own)).toBeUndefined();
  expect(vocabularyReport(row, own)).toEqual({
    statements: ["bbbb1111", "bbbb2222"],
    // The records and Lean's report must agree in both directions.
    missing: [
      `statement bbbb2222 uses ${V} and does not link its definition`,
      `statement bbbb3333 links the definition of ${V}, which its Lean type does not use`,
    ],
    stated: [],
    restated: ["aaaa1111"],
    // An equivalence to a statement outside the vocabulary restates nothing.
    notRestated: ["aaaa2222"],
  });
  // A row whose own statement is a statement of the vocabulary is stated there, not restated.
  const moved = vocabularyReport({ ...row, uses: [{ sense: "dddd5555", statements: ["bbbb1111", "aaaa2222"] }] }, own);
  expect([moved?.stated, moved?.restated, moved?.notRestated]).toEqual([["bbbb1111"], [], ["aaaa2222"]]);
});

test("a question is stated in the floor vocabulary only when every answer names statements declared there", () => {
  const floor: Facts = {
    ...facts,
    statements: [
      { id: "aaaa1111-0000", definition_ids: [], lean_declaration: "TruthCore.Floor.A" },
      { id: "aaaa2222-0000", definition_ids: [], lean_declaration: "TruthCore.Floor.B" },
      { id: "aaaa3333-0000", definition_ids: [], lean_declaration: "T.Older" },
    ],
  };
  const answer = (records: string[]) => ({ text: records.join("+") || "none", records, verdict: "assumed" as const, level: 0 });
  const question = (answers: ReturnType<typeof answer>[]) => ({ id: "q", group: "floor", question: "?", status: "assumed" as const, answers });
  expect(vocabularyStanding(question([answer(["aaaa1111"]), answer(["aaaa2222"])]), floor)).toEqual({ moved: true, missing: [] });
  expect(vocabularyStanding(question([answer(["aaaa1111"]), answer(["aaaa3333"])]), floor).missing).toEqual(["statement aaaa3333 is not declared in the floor vocabulary"]);
  expect(vocabularyStanding(question([answer(["aaaa1111"]), answer([])]), floor).missing).toEqual(["\"none\" names no statement"]);
  expect(vocabularyStanding(question([]), floor).moved).toBe(false);
});

test("the recorded check results are read by the method's rule: stop at the first check where the answers differ", () => {
  const answer = (results: [number, "fail" | "pass" | "untested", string[]?][]) => ({
    text: "a", records: [], verdict: "accepted" as const, level: 1,
    checks: results.map(([check, result, bridges]) => ({ check, result, account: "x", bridges })),
  });
  const passes = answer([[1, "pass"], [2, "pass"], [3, "pass"]]);
  // The first failure decides. A later failure without a bridge, with the winner passing up to it, makes the verdict hold without the bridges.
  expect(decision(passes, answer([[1, "pass"], [2, "fail", ["b"]], [3, "fail"]]))).toEqual({ check: 2, bridges: ["b"], withoutBridges: 3 });
  expect(decision(passes, answer([[1, "fail"]]))).toEqual({ check: 1, bridges: [], withoutBridges: 1 });
  expect(decision(passes, answer([[1, "pass"], [2, "fail", ["b"]], [3, "pass"]]))).toEqual({ check: 2, bridges: ["b"] });
  // At checks 5 and 6 the bridges of a failure always stay conditions (method, Verdict).
  expect(decision(answer([1, 2, 3, 4, 5, 6].map((check) => [check, "pass"] as [number, "pass"])), answer([[1, "pass"], [2, "pass"], [3, "pass"], [4, "pass"], [5, "fail", ["b"]], [6, "fail"]]))).toEqual({ check: 5, bridges: ["b"] });
  expect(decision(answer([1, 2, 3, 4, 5, 6].map((check) => [check, "pass"] as [number, "pass"])), answer([[1, "pass"], [2, "fail", ["b"]], [3, "pass"], [4, "pass"], [5, "fail"]]))).toEqual({ check: 2, bridges: ["b"] });
  // The winner fails a check before the failure without a bridge: the verdict keeps its conditions.
  expect(decision(answer([[1, "pass"], [2, "fail"], [3, "pass"]]), answer([[1, "fail", ["b"]], [2, "pass"], [3, "fail"]]))).toEqual({ check: 1, bridges: ["b"] });
  // A check untested on the loser that the winner passes cannot reverse a later failure (method, Verdict).
  expect(decision(passes, answer([[1, "pass"], [2, "untested"], [3, "fail"]]))).toEqual({ check: 3, bridges: [], withoutBridges: 3 });
  // A check untested on the preferred answer, or failed by it, before any difference gives no decision.
  expect(decision(answer([[1, "pass"]]), answer([[1, "pass"], [2, "fail"]])).problem).toBe("check 2 is untested on the preferred answer before any difference");
  expect(decision(answer([[1, "fail"]]), answer([[1, "fail"]])).problem).toBe("the preferred answer fails check 1");
  const six = (result: "pass") => answer([1, 2, 3, 4, 5, 6].map((check) => [check, result] as [number, "pass"]));
  expect(decision(six("pass"), six("pass")).problem).toBe("no check separates the two answers");
});

test("a row's check results, older statements and verdict have to agree", () => {
  const tied: Facts = {
    ...facts,
    statements: [
      { id: "aaaa1111-0000", definition_ids: [], lean_declaration: "TruthCore.Floor.A" },
      { id: "aaaa2222-0000", definition_ids: [], lean_declaration: "T.Older" },
      { id: "aaaa4444-0000", definition_ids: [], lean_declaration: "TruthCore.Floor.B" },
    ],
    equivalents: (id) => (id === "aaaa2222-0000" ? ["aaaa1111-0000"] : []),
  };
  const all = (result: "pass" | "fail", bridges?: string[]) => [1, 2, 3, 4, 5, 6].map((check) => ({ check, result: check === 2 ? result : "pass" as const, account: "x", bridges: check === 2 ? bridges : undefined }));
  const winner = {
    text: "w", records: ["aaaa1111"], older: ["aaaa2222", "aaaa3333"], verdict: "accepted" as const, level: 1, decided: "check 3, by failure",
    checks: [{ check: 1, result: "pass" as const, account: "x", theorems: ["T.gone"] }, { check: 2, result: "pass" as const, account: " ", bridges: ["b"] }],
  };
  const loser = { text: "l", records: ["aaaa4444"], verdict: "rejected" as const, level: 1, decided: "check 2", checks: all("fail", ["b", "c"]) };
  const data: Investigation = {
    edition: { number: 1, date: "", bar: 1, note: "" }, targets: [], queue: [], meaning: [], proved: [], landscape: [],
    questions: [{ id: "q", group: "floor", question: "?", status: "accepted", answers: [winner, loser] }],
  };
  expect(problems(data, index, tied)).toEqual([
    "aaaa3333 names no record",
    "aaaa4444 names no record",
    "q: no recorded equivalence ties the older statement aaaa3333 to a statement of \"w\"",
    "q: Lean has no theorem T.gone",
    "q: check 2 of \"w\" gives no account",
    "q: check 2 of \"w\" lists bridges and is not a fail",
    "q: the checks of \"w\" first differ at check 2; the row says check 3, by failure",
    "q: the failure at check 2 needs a bridge that the accepted answer does not list as a condition: b",
    "q: the failure at check 2 needs a bridge that the accepted answer does not list as a condition: c",
    "q: \"w\" is at level 1 with 2 of 6 checks run",
  ]);
  // A question stated in the vocabulary with a verdict needs check results on every answer.
  data.questions[0].answers = [{ ...winner, older: [], checks: undefined }, { ...loser, checks: undefined }];
  expect(problems(data, index, tied).slice(1)).toEqual(["q is stated in the floor vocabulary with a verdict, and an answer carries no check results"]);
  data.questions[0].answers = [{ ...winner, older: ["aaaa2222"], decided: "check 2, by failure", conditions: ["b", "c"], checks: all("pass") }, loser];
  expect(problems(data, index, tied).slice(1)).toEqual([]);
  // The loser also fails check 3 with no bridge: both rows name that check, and the bridges are no conditions.
  const free = { ...loser, checks: loser.checks.map((check) => (check.check === 3 ? { ...check, result: "fail" as const } : check)) };
  data.questions[0].answers = [{ ...winner, older: ["aaaa2222"], decided: "check 2, by failure", conditions: ["b", "other"], checks: all("pass") }, free];
  expect(problems(data, index, tied).slice(1)).toEqual([
    "q: \"l\" also fails check 3 with no bridge; the row of \"w\" does not name that check",
    "q: \"l\" also fails check 3 with no bridge; the row of \"l\" does not name that check",
    "q: the verdict holds without the bridges, by the failure at check 3; this one is listed as a condition: b",
  ]);
  data.questions[0].answers = [
    { ...winner, older: ["aaaa2222"], decided: "check 2, by failure; check 3 without bridges", conditions: ["other"], checks: all("pass") },
    { ...free, decided: "check 2; check 3 without bridges" },
  ];
  expect(problems(data, index, tied).slice(1)).toEqual([]);
  // A second rejected answer fails check 2 on the same bridge and nothing later: the bridge stays a condition.
  const second = { ...loser, text: "m", checks: all("fail", ["b"]) };
  data.questions[0].answers = [
    { ...winner, older: ["aaaa2222"], decided: "check 2, by failure; check 3 without bridges", conditions: [], checks: all("pass") },
    { ...free, decided: "check 2; check 3 without bridges" },
    { ...second, decided: "check 2; check 4 without bridges" },
  ];
  const real = () => problems(data, index, tied).filter((problem) => !problem.endsWith("names no record"));
  expect(real()).toEqual([
    "q: the failure at check 2 needs a bridge that the accepted answer does not list as a condition: b",
    "q: the row of \"m\" names a check without bridges, and the recorded checks give none after the deciding one",
  ]);
  data.questions[0].answers = [
    { ...winner, older: ["aaaa2222"], decided: "check 2, by failure; check 3 without bridges", conditions: ["b"], checks: all("pass") },
    { ...free, decided: "check 2; check 3 without bridges" },
    { ...second, decided: "check 2" },
  ];
  expect(real()).toEqual([]);
});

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
  // What the floor vocabulary has for a term is read off the corpus: every statement of
  // the vocabulary links exactly the terms its Lean type uses, and a statement of the
  // floor counts as restated only where a recorded equivalence ties it to one of them.
  for (const row of data.meaning) {
    const report = vocabularyReport(row, corpusFacts);
    if (!row.vocabulary?.length) continue;
    expect([row.term, report?.missing]).toEqual([row.term, []]);
    expect(report?.statements.length).toBeGreaterThan(0);
    expect([...(report?.stated ?? []), ...(report?.restated ?? []), ...(report?.notRestated ?? [])].sort()).toEqual([...new Set(row.uses.flatMap((use) => use.statements))].sort());
  }
  expect(counts.restated).toBeLessThanOrEqual(counts.inVocabulary);
  // Which questions are stated in the vocabulary is read off the records as well.
  expect(counts.moved).toBe(data.questions.filter((question) => vocabularyStanding(question, corpusFacts).moved).length);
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
