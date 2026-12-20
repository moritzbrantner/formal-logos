/**
 * The state of the investigation under `docs/method.md`: the edition, the
 * queue, the verdicts, the floor of meaning and what earlier work changed.
 * The data is `docs/investigation.json`; this module types it, resolves its
 * short record ids against the corpus and checks that it hangs together.
 */

export type Verdict = "accepted" | "rejected" | "tied" | "blocked" | "assumed" | "not yet compared";
export type QuestionStatus = "accepted" | "tied" | "blocked" | "assumed" | "queued";
export type MeaningState = "in Lean" | "by tag" | "open";

export type CheckResult = "fail" | "pass" | "untested";
/**
 * The result of one of the six checks on one answer.
 *
 * `account` is the mechanism of a fail, what was tried for a pass, or what
 * would test an untested check. `bridges` are the further premises a fail
 * needs; a fail with bridges holds only for whoever grants them. `records`
 * and `theorems` are what the account cites.
 */
export type Check = {
  check: number; result: CheckResult; account: string;
  bridges?: string[]; records?: string[]; theorems?: string[];
};
export type Answer = {
  text: string;
  /** The statements that state the answer. */
  records: string[];
  /** Older statements a recorded equivalence ties to one of `records`. */
  older?: string[];
  /** The check results the verdict cites. Where both answers of a decided pair carry them, `decision` is computed. */
  checks?: Check[];
  verdict: Verdict;
  decided?: string;
  level: number;
  price?: string;
  conditions?: string[];
  note?: string;
};
export type Question = {
  id: string;
  group: string;
  question: string;
  status: QuestionStatus;
  parked?: string;
  answers: Answer[];
};
/** A test a queue item names. `theorem` is the Lean theorem that settles it, once there is one. */
export type QueueTest = { name: string; claim: string; theorem?: string };
export type QueueItem = { id: string; question: string; why: string; unblocks: string[]; source: string; tests?: QueueTest[] };
/** One sense of the term, by its definition record, and the statements on the floor that use it. */
export type MeaningUse = { sense: string; statements: string[] };
/**
 * A basic term. Its state is computed (`meaningReport`), never written here.
 * `caveats` are judged reasons, from a review, why the term is not fixed even
 * where the records agree: what is written by hand can lower a state and never
 * raise it. `challenged` records an independent review of the row.
 * `vocabulary` names the term's declarations in the floor vocabulary
 * (`TruthCore.Floor`). It does not enter the state, which is about the
 * statements the verdicts rest on; what the vocabulary has for the term is
 * computed apart (`vocabularyReport`).
 */
export type MeaningRow = {
  term: string; uses: MeaningUse[]; vocabulary?: string[];
  caveats?: string[]; challenged: boolean; note: string;
};
/** A proof a verdict relies on: verified results by record, or Lean theorems by qualified name. */
export type Proved = { text: string; records: string[]; theorems?: string[]; used_by: string };
export type LandscapeEntry = { date: string; title: string; change: string; source: string };
export type Investigation = {
  edition: { number: number; date: string; bar: number; note: string };
  targets: string[];
  queue: QueueItem[];
  questions: Question[];
  meaning: MeaningRow[];
  proved: Proved[];
  landscape: LandscapeEntry[];
};

export type RecordKind = "statements" | "results" | "definitions" | "disambiguations";
export type RecordRef = { prefix: string; kind: RecordKind; id: string; label: string };
/** Every corpus record the pages may cite, by kind. */
export type RecordIndex = Record<RecordKind, { id: string; label: string }[]>;

/** What the corpus and the Lean source say, as far as the checks below read them. */
export type Facts = {
  definitions: { id: string; lean_declaration?: string }[];
  statements: { id: string; definition_ids: string[]; lean_declaration?: string }[];
  /** Every active sense entry of every disambiguation, with the binders tagged as expressing it. */
  senses: { definition_id: string; label: string; lean_declaration?: string; tagged: string[] }[];
  hasLean: (name: string) => boolean;
  /** The declarations the type of a statement's declaration reaches or unfolds, as Lean reports them. */
  uses: (declaration: string) => string[] | undefined;
  /** The statements a `logically_equivalent_to` relation ties to this one, in either direction. */
  equivalents: (statementId: string) => string[];
};

export const LEVEL_NAMES = ["Assumed", "Checked", "Challenged", "Formal"] as const;

/** The record a short id names, or the reason it names none. */
export function resolveRecord(index: RecordIndex, prefix: string): RecordRef | string {
  const hits = (Object.keys(index) as RecordKind[]).flatMap((kind) =>
    index[kind].filter((record) => record.id.startsWith(prefix)).map((record) => ({ prefix, kind, ...record })));
  if (hits.length === 1) return hits[0];
  return hits.length ? `${prefix} names ${hits.length} records` : `${prefix} names no record`;
}

export function allRecordPrefixes(data: Investigation) {
  return [
    ...data.questions.flatMap((question) => question.answers.flatMap((answer) =>
      [...answer.records, ...(answer.older ?? []), ...(answer.checks ?? []).flatMap((check) => check.records ?? [])])),
    ...data.meaning.flatMap((row) => row.uses.flatMap((use) => [use.sense, ...use.statements])),
    ...data.proved.flatMap((row) => row.records),
  ];
}

/**
 * The state of a term's meaning, with the reasons.
 *
 * - "in Lean": each sense named is one definition whose Lean declaration
 *   exists, every sense record of that definition names the same declaration,
 *   and the Lean type of every listed statement uses that declaration.
 * - "by tag": the same, except that for some statements Lean leaves the
 *   predicate open and only an authored tag on the statement's declaration says
 *   which sense it has (`byTag`).
 * - "open": anything else, including any judged caveat (`missing`).
 *
 * Lean can show that two statements use one declaration. It cannot show that
 * the declaration means what the definition record says.
 */
export function meaningReport(row: MeaningRow, facts: Facts): { state: MeaningState; missing: string[]; byTag: string[] } {
  const missing: string[] = [...(row.caveats ?? [])];
  const byTag: string[] = [];
  if (!row.uses.length) missing.push("no sense is named");
  for (const use of row.uses) {
    const definitions = facts.definitions.filter((definition) => definition.id.startsWith(use.sense));
    if (definitions.length !== 1) {
      missing.push(`${use.sense} names ${definitions.length} definitions`);
      continue;
    }
    const definition = definitions[0];
    const declaration = definition.lean_declaration;
    if (!declaration) missing.push(`definition ${use.sense} names no Lean declaration`);
    else if (!facts.hasLean(declaration)) missing.push(`Lean has no declaration ${declaration}`);
    const senses = facts.senses.filter((entry) => entry.definition_id === definition.id);
    for (const sense of senses) {
      if (!sense.lean_declaration) missing.push(`${sense.label} names no Lean declaration`);
      else if (sense.lean_declaration !== declaration) missing.push(`${sense.label} names ${sense.lean_declaration}, its definition names ${declaration ?? "none"}`);
    }
    const tagged = new Set(senses.flatMap((sense) => sense.tagged));
    if (!use.statements.length) missing.push(`no statement is listed for ${use.sense}`);
    for (const prefix of use.statements) {
      const statements = facts.statements.filter((statement) => statement.id.startsWith(prefix));
      if (statements.length !== 1) {
        missing.push(`${prefix} names ${statements.length} statements`);
        continue;
      }
      const statement = statements[0];
      if (!statement.definition_ids.includes(definition.id)) missing.push(`statement ${prefix} does not link definition ${use.sense}`);
      if (!statement.lean_declaration) {
        missing.push(`statement ${prefix} names no Lean declaration`);
        continue;
      }
      const used = facts.uses(statement.lean_declaration);
      if (!used) missing.push(`no Lean report on ${statement.lean_declaration}`);
      else if (declaration && (statement.lean_declaration === declaration || used.includes(declaration))) continue;
      else if ([statement.lean_declaration, ...used].some((name) => tagged.has(name))) byTag.push(prefix);
      else missing.push(`the Lean type of statement ${prefix} does not use ${declaration ?? "the sense"}; only the record link says which sense is meant`);
    }
  }
  return { state: missing.length ? "open" : byTag.length ? "by tag" : "in Lean", missing, byTag };
}

const FLOOR = "TruthCore.Floor.";

/**
 * What the floor vocabulary has for the term, read off the corpus and Lean's
 * report. Nothing here is written by hand except which declarations are the
 * term's (`vocabulary`).
 *
 * - `statements`: the statements declared in `TruthCore.Floor` whose Lean type
 *   uses one of those declarations.
 * - `missing`: where the records and Lean's report disagree about them.
 * - `stated`: the term's own statements, the ones the verdicts rest on, that
 *   are themselves among `statements`. Whether the question's answers name
 *   them is computed apart (`vocabularyStanding`); nothing here ties the two.
 * - `restated` and `notRestated`: the rest of the term's own statements, by
 *   whether a recorded equivalence ties each to one of `statements`. Without
 *   one, the vocabulary's statements are new statements in a new sense and
 *   restate nothing.
 *
 * An equivalence is a record that names a theorem. That the theorem says what
 * the record claims is a reviewer's judgment, and no verdict rests on the
 * vocabulary's statements until its question is moved to them.
 */
export function vocabularyReport(row: MeaningRow, facts: Facts) {
  if (!row.vocabulary?.length) return undefined;
  const missing: string[] = [];
  const definitionOf = new Map<string, string>();
  for (const name of row.vocabulary) {
    const definitions = facts.definitions.filter((definition) => definition.lean_declaration === name);
    if (definitions.length !== 1) missing.push(`${name} has ${definitions.length} definition records`);
    else definitionOf.set(name, definitions[0].id);
    for (const sense of facts.senses.filter((entry) => entry.definition_id === definitions[0]?.id)) {
      if (sense.lean_declaration !== name) missing.push(`${sense.label} names ${sense.lean_declaration ?? "no declaration"}, its definition names ${name}`);
    }
  }
  const statements: string[] = [];
  for (const statement of facts.statements) {
    if (!statement.lean_declaration?.startsWith(FLOOR)) continue;
    const used = facts.uses(statement.lean_declaration);
    if (!used) {
      missing.push(`no Lean report on ${statement.lean_declaration}`);
      continue;
    }
    let usesTerm = false;
    for (const [name, definition] of definitionOf) {
      const inType = used.includes(name);
      const linked = statement.definition_ids.includes(definition);
      usesTerm ||= inType;
      if (inType && !linked) missing.push(`statement ${statement.id.slice(0, 8)} uses ${name} and does not link its definition`);
      if (linked && !inType) missing.push(`statement ${statement.id.slice(0, 8)} links the definition of ${name}, which its Lean type does not use`);
    }
    if (usesTerm) statements.push(statement.id);
  }
  const own = [...new Set(row.uses.flatMap((use) => use.statements))];
  const tied = (prefix: string) => facts.statements
    .filter((statement) => statement.id.startsWith(prefix))
    .some((statement) => facts.equivalents(statement.id).some((other) => statements.includes(other)));
  const stated = (prefix: string) => statements.some((id) => id.startsWith(prefix));
  return {
    statements: statements.map((id) => id.slice(0, 8)).sort(),
    missing,
    stated: own.filter(stated),
    restated: own.filter((prefix) => !stated(prefix) && tied(prefix)),
    notRestated: own.filter((prefix) => !stated(prefix) && !tied(prefix)),
  };
}

/**
 * Whether a question is stated in the floor vocabulary: every answer names at
 * least one statement, and each statement an answer names is declared under
 * `TruthCore.Floor` (the vocabulary, its models and its adapters; that an
 * answer names a statement of the vocabulary itself is for the reviewer).
 * Computed from the records; `missing` says what is not.
 * It says where the answers are stated. It is no finding that a verdict holds.
 */
export function vocabularyStanding(question: Question, facts: Facts): { moved: boolean; missing: string[] } {
  const missing: string[] = [];
  if (!question.answers.length) missing.push("no answer is recorded");
  for (const answer of question.answers) {
    if (!answer.records.length) missing.push(`"${answer.text}" names no statement`);
    for (const prefix of answer.records) {
      const statements = facts.statements.filter((statement) => statement.id.startsWith(prefix));
      if (statements.length !== 1) missing.push(`${prefix} names ${statements.length} statements`);
      else if (!statements[0].lean_declaration?.startsWith(FLOOR)) missing.push(`statement ${prefix} is not declared in the floor vocabulary`);
    }
  }
  return { moved: !missing.length, missing };
}

/** Checks 1 to 4 are decided by failure; 5 and 6 by comparison (method, Verdict). */
const BY_FAILURE = 4;

export const CHECK_NAMES = ["Contradiction", "Cannot be held", "Self-undermining", "Arbitrary exception", "Explains less", "Costs more"] as const;

/**
 * Where the recorded check results separate two answers, by the rule of
 * `docs/method.md` (Verdict): stop at the first check where they differ.
 *
 * - `check`: the first check the loser fails and the winner passes. A check
 *   that is untested on the loser and that the winner passes does not stop
 *   the reading, because it cannot reverse the comparison once the loser
 *   fails a later check the winner passes (method, Verdict).
 * - `bridges`: the further premises that failure needs. They are conditions
 *   of the verdict unless `withoutBridges` is given.
 * - `withoutBridges`: the first of checks 1 to 4 that the loser fails with
 *   no bridge, with the winner passing it and every check before it. The
 *   verdict against this loser then holds for a reader who grants no bridge,
 *   decided at this check, and needs no bridge as a condition (method,
 *   Verdict; owner decision, 2026-12-16). At checks 5 and 6 the bridges of a
 *   failure always stay conditions.
 * - `problem`: why the results give no decision (a check untested on the
 *   winner first, a check the winner fails, or no difference). This is
 *   stricter than the method on purpose: two answers that fail the same
 *   early check alike and differ later are not read as decided.
 *
 * It reads what the board records. Whether a recorded fail is a real one is
 * the judgment of the worker and the reviewer.
 */
export function decision(winner: Pick<Answer, "checks">, loser: Pick<Answer, "checks">): { check?: number; bridges?: string[]; withoutBridges?: number; problem?: string } {
  const at = (answer: Pick<Answer, "checks">, check: number) => (answer.checks ?? []).find((entry) => entry.check === check);
  let first: { check: number; bridges: string[] } | undefined;
  for (let check = 1; check <= CHECK_NAMES.length; check += 1) {
    const won = at(winner, check)?.result ?? "untested";
    const lost = at(loser, check);
    if (won === "fail") {
      if (!first) return { problem: `the preferred answer fails check ${check}` };
      break;
    }
    if (won === "untested") {
      if (!first) return { problem: `check ${check} is untested on the preferred answer before any difference` };
      break;
    }
    if (lost?.result === "fail") {
      first ??= { check, bridges: lost.bridges ?? [] };
      if (!lost.bridges?.length) return check <= BY_FAILURE ? { ...first, withoutBridges: check } : first;
    }
  }
  return first ?? { problem: "no check separates the two answers" };
}

/** The tests of a queue item that a Lean theorem settles. */
export function testsProved(item: QueueItem) {
  return (item.tests ?? []).filter((test) => test.theorem).length;
}

/** Problems that would make a page wrong; empty when the data is coherent. */
export function problems(data: Investigation, index: RecordIndex, facts: Facts): string[] {
  const found: string[] = [];
  const questionIds = new Set(data.questions.map((question) => question.id));
  if (questionIds.size !== data.questions.length) found.push("two questions share an id");
  if (new Set(data.queue.map((item) => item.id)).size !== data.queue.length) found.push("two queue items share an id");
  for (const item of data.queue) {
    for (const id of item.unblocks) if (!questionIds.has(id)) found.push(`queue item ${item.id} unblocks unknown question ${id}`);
  }
  for (const prefix of allRecordPrefixes(data)) {
    const resolved = resolveRecord(index, prefix);
    if (typeof resolved === "string") found.push(resolved);
  }
  for (const item of data.queue) {
    for (const test of item.tests ?? []) {
      if (test.theorem && !facts.hasLean(test.theorem)) found.push(`queue item ${item.id}: Lean has no theorem ${test.theorem}`);
    }
  }
  for (const row of data.proved) {
    if (!row.records.length && !row.theorems?.length) found.push(`"${row.text}" cites neither a result nor a theorem`);
    for (const prefix of row.records) {
      const resolved = resolveRecord(index, prefix);
      if (typeof resolved !== "string" && resolved.kind !== "results") found.push(`${prefix} is cited as a proof and is not a result`);
    }
    for (const theorem of row.theorems ?? []) if (!facts.hasLean(theorem)) found.push(`Lean has no theorem ${theorem}`);
  }
  for (const row of data.meaning) {
    for (const name of row.vocabulary ?? []) if (!facts.hasLean(name)) found.push(`${row.term}: Lean has no declaration ${name}`);
  }
  for (const question of data.questions) {
    const accepted = question.answers.filter((answer) => answer.verdict === "accepted");
    if (accepted.length > 1) found.push(`${question.id} has two accepted answers`);
    if ((question.status === "accepted") !== (accepted.length === 1)) found.push(`${question.id}: status and answers disagree`);
    if ((question.status === "blocked" || question.status === "tied") && !question.parked) {
      found.push(`${question.id} is ${question.status} and does not say what would reopen it`);
    }
    for (const answer of question.answers) {
      if (answer.level < 0 || answer.level >= LEVEL_NAMES.length) found.push(`${question.id}: level ${answer.level}`);
      if (answer.verdict === "accepted" && answer.level < 1) found.push(`${question.id}: accepted below level 1`);
      const own = answer.records.flatMap((prefix) => facts.statements.filter((statement) => statement.id.startsWith(prefix)));
      for (const prefix of answer.older ?? []) {
        const older = facts.statements.filter((statement) => statement.id.startsWith(prefix));
        const tied = older.some((statement) => facts.equivalents(statement.id).some((id) => own.some((mine) => mine.id === id)));
        if (!tied) found.push(`${question.id}: no recorded equivalence ties the older statement ${prefix} to a statement of "${answer.text}"`);
      }
      const numbers = (answer.checks ?? []).map((check) => check.check);
      if (numbers.some((number, at) => number < 1 || number > CHECK_NAMES.length || (at > 0 && number <= numbers[at - 1]))) {
        found.push(`${question.id}: the checks of "${answer.text}" are not numbered 1 to ${CHECK_NAMES.length} in order`);
      }
      for (const check of answer.checks ?? []) {
        if (!check.account.trim()) found.push(`${question.id}: check ${check.check} of "${answer.text}" gives no account`);
        if (check.bridges?.length && check.result !== "fail") found.push(`${question.id}: check ${check.check} of "${answer.text}" lists bridges and is not a fail`);
        for (const theorem of check.theorems ?? []) if (!facts.hasLean(theorem)) found.push(`${question.id}: Lean has no theorem ${theorem}`);
      }
    }
    const decided = question.status === "accepted";
    if (decided && vocabularyStanding(question, facts).moved && question.answers.some((answer) => !answer.checks?.length)) {
      found.push(`${question.id} is stated in the floor vocabulary with a verdict, and an answer carries no check results`);
    }
    // Bridges still needed against some rejected answer, and bridges the verdict holds without.
    const needed = new Set<string>();
    const dropped = new Map<string, number>();
    for (const loser of question.answers.filter((answer) => answer.verdict === "rejected" && answer.checks)) {
      const winner = accepted.length === 1 ? accepted[0] : undefined;
      if (!winner?.checks) continue;
      const read = decision(winner, loser);
      if (read.check === undefined) {
        found.push(`${question.id}: "${loser.text}" is rejected and ${read.problem}`);
        continue;
      }
      for (const answer of [winner, loser]) {
        if (!answer.decided?.startsWith(`check ${read.check}`)) found.push(`${question.id}: the checks of "${answer.text}" first differ at check ${read.check}; the row says ${answer.decided ?? "nothing"}`);
      }
      const free = read.withoutBridges !== undefined && read.withoutBridges !== read.check ? read.withoutBridges : undefined;
      if (read.withoutBridges === undefined) {
        for (const bridge of read.bridges ?? []) {
          needed.add(bridge);
          if (!winner.conditions?.includes(bridge)) found.push(`${question.id}: the failure at check ${read.check} needs a bridge that the accepted answer does not list as a condition: ${bridge}`);
        }
      } else if (free !== undefined) {
        // The verdict against this answer holds without the bridges of its earlier failures (method, Verdict).
        for (const check of loser.checks ?? []) if (check.check < free) for (const bridge of check.bridges ?? []) dropped.set(bridge, free);
      }
      for (const answer of [winner, loser]) {
        const named = / without bridges/.test(answer.decided ?? "");
        if (free !== undefined && !answer.decided?.includes(`check ${free} without bridges`)) found.push(`${question.id}: "${loser.text}" also fails check ${free} with no bridge; the row of "${answer.text}" does not name that check`);
        if (free === undefined && named && answer === loser) found.push(`${question.id}: the row of "${answer.text}" names a check without bridges, and the recorded checks give none after the deciding one`);
      }
      // Level 1 is "ran every check" (method, The bar), and the price is read from the later checks.
      for (const answer of [winner, loser]) {
        const tested = (answer.checks ?? []).filter((check) => check.result !== "untested").length;
        if (answer.level >= 1 && tested < CHECK_NAMES.length) found.push(`${question.id}: "${answer.text}" is at level ${answer.level} with ${tested} of ${CHECK_NAMES.length} checks run`);
      }
    }
    // A bridge that is also a condition for another reason cannot be told apart here and is reported too.
    for (const [bridge, check] of dropped) {
      if (!needed.has(bridge) && accepted[0]?.conditions?.includes(bridge)) found.push(`${question.id}: the verdict holds without the bridges, by the failure at check ${check}; this one is listed as a condition: ${bridge}`);
    }
  }
  return found;
}

export function nextQuestions(data: Investigation, count = 3) {
  return data.queue.slice(0, count);
}

/** Answers with a given verdict, each with its question. */
export function answersWith(data: Investigation, verdict: Verdict) {
  return data.questions.flatMap((question) =>
    question.answers.filter((answer) => answer.verdict === verdict).map((answer) => ({ question, answer })));
}

export function tally(data: Investigation, facts: Facts) {
  const count = (status: QuestionStatus) => data.questions.filter((question) => question.status === status).length;
  return {
    accepted: count("accepted"),
    blocked: count("blocked"),
    tied: count("tied"),
    assumed: count("assumed"),
    queued: count("queued"),
    acceptedAtBar: answersWith(data, "accepted").filter(({ answer }) => answer.level >= data.edition.bar).length,
    challenged: answersWith(data, "accepted").filter(({ answer }) => answer.level >= 2).length,
    meaningInLean: data.meaning.filter((row) => meaningReport(row, facts).state === "in Lean").length,
    meaningByTag: data.meaning.filter((row) => meaningReport(row, facts).state === "by tag").length,
    meaningTotal: data.meaning.length,
    questions: data.questions.length,
    moved: data.questions.filter((question) => vocabularyStanding(question, facts).moved).length,
    inVocabulary: data.meaning.filter((row) => vocabularyReport(row, facts)).length,
    restated: data.meaning.filter((row) => {
      const report = vocabularyReport(row, facts);
      return report && !report.missing.length && report.restated.length > 0 && !report.notRestated.length;
    }).length,
  };
}

export function recordHref(ref: RecordRef) {
  return `/${ref.kind}/${ref.id}`;
}
