/**
 * The state of the investigation under `docs/method.md`: the edition, the
 * queue, the verdicts, the floor of meaning and what earlier work changed.
 * The data is `docs/investigation.json`; this module types it, resolves its
 * short record ids against the corpus and checks that it hangs together.
 */

export type Verdict = "accepted" | "rejected" | "tied" | "blocked" | "assumed" | "not yet compared";
export type QuestionStatus = "accepted" | "tied" | "blocked" | "assumed" | "queued";
export type MeaningState = "sound" | "repaired" | "partly repaired" | "open";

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
export type QueueItem = { id: string; question: string; why: string; unblocks: string[]; source: string };
export type MeaningRow = { term: string; records: string[]; state: MeaningState; note: string };
export type Proved = { text: string; records: string[]; lean?: string; used_by: string };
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
    ...data.meaning.flatMap((row) => row.records),
    ...data.proved.flatMap((row) => row.records),
  ];
}

/** Problems that would make a page wrong; empty when the data is coherent. */
export function problems(data: Investigation, index: RecordIndex): string[] {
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

export function tally(data: Investigation) {
  const count = (status: QuestionStatus) => data.questions.filter((question) => question.status === status).length;
  return {
    accepted: count("accepted"),
    blocked: count("blocked"),
    tied: count("tied"),
    assumed: count("assumed"),
    queued: count("queued"),
    acceptedAtBar: answersWith(data, "accepted").filter(({ answer }) => answer.level >= data.edition.bar).length,
    challenged: answersWith(data, "accepted").filter(({ answer }) => answer.level >= 2).length,
    meaningSound: data.meaning.filter((row) => row.state === "sound" || row.state === "repaired").length,
    meaningTotal: data.meaning.length,
  };
}

export function recordHref(ref: RecordRef) {
  return `/${ref.kind}/${ref.id}`;
}
