/**
 * The state of the investigation under `docs/method.md`: the edition, the
 * queue, the verdicts, the floor of meaning and what earlier work changed.
 * The data is `docs/investigation.json`; this module types it, resolves its
 * short record ids against the corpus and checks that it hangs together.
 */

export type Verdict = "accepted" | "rejected" | "tied" | "blocked" | "assumed" | "not yet compared";
export type QuestionStatus = "accepted" | "tied" | "blocked" | "assumed" | "queued";
export type MeaningState = "in Lean" | "by tag" | "open";

export type Answer = {
  text: string;
  records: string[];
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
 * (`TruthCore.Floor`). `restated` lists the term's senses in that vocabulary
 * with the floor statements restated in them. Neither enters the state, which
 * is about the statements the verdicts rest on; the restatement has its own
 * computed state (`restatedReport`), and `restated_challenged` says whether an
 * independent review has read it.
 */
export type MeaningRow = {
  term: string; uses: MeaningUse[]; vocabulary?: string[]; restated?: MeaningUse[]; restated_challenged?: boolean;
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
    ...data.questions.flatMap((question) => question.answers.flatMap((answer) => answer.records)),
    ...data.meaning.flatMap((row) => [...row.uses, ...(row.restated ?? [])].flatMap((use) => [use.sense, ...use.statements])),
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

/** The state of the term as restated in the floor vocabulary, by the same test; none when it is not restated. */
export function restatedReport(row: MeaningRow, facts: Facts) {
  return row.restated?.length ? meaningReport({ ...row, uses: row.restated, caveats: [] }, facts) : undefined;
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
    restatedInLean: data.meaning.filter((row) => restatedReport(row, facts)?.state === "in Lean").length,
    restatedChallenged: data.meaning.filter((row) => row.restated?.length && row.restated_challenged).length,
  };
}

export function recordHref(ref: RecordRef) {
  return `/${ref.kind}/${ref.id}`;
}
