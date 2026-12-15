import Link from "@/components/link";
import { CHECK_NAMES, LEVEL_NAMES, recordHref, type Answer, type Question, type QuestionStatus, type RecordRef, type Verdict } from "@/lib/investigation";

const COLOURS: Record<Verdict | QuestionStatus, string> = {
  accepted: "var(--status-defended)",
  rejected: "var(--status-objection)",
  blocked: "var(--status-open)",
  tied: "var(--status-transcription)",
  assumed: "var(--status-alternative)",
  queued: "var(--status-source-only)",
  "not yet compared": "var(--status-source-only)",
};

const PAGES = [
  { href: "/investigation", label: "Overview" },
  { href: "/investigation/method", label: "Method" },
  { href: "/investigation/floor", label: "Floor" },
  { href: "/investigation/board", label: "Board" },
  { href: "/investigation/calibration", label: "Calibration" },
];

export function InvestigationNav({ current }: { current: string }) {
  return <nav aria-label="Investigation" className="mt-6 flex flex-wrap gap-x-6 gap-y-2 border-b border-[var(--line)] pb-3 text-sm">
    {PAGES.map((page) => page.href === current
      ? <span aria-current="page" className="font-medium" key={page.href}>{page.label}</span>
      : <Link className="link-quiet text-[var(--muted)]" href={page.href} key={page.href}>{page.label}</Link>)}
  </nav>;
}

/** A verdict or status as a word with a coloured mark; the word carries the meaning. */
export function Mark({ value }: { value: Verdict | QuestionStatus }) {
  return <span className="inline-flex items-center gap-2 whitespace-nowrap">
    <span aria-hidden className="inline-block h-2.5 w-2.5 rounded-full" style={{ background: COLOURS[value] }} />
    <span className="font-medium first-letter:uppercase">{value}</span>
  </span>;
}

export function Level({ level }: { level: number }) {
  return <span className="whitespace-nowrap text-[var(--muted)]">level {level}, {LEVEL_NAMES[level].toLowerCase()}</span>;
}

export function Records({ refs }: { refs: RecordRef[] }) {
  if (!refs.length) return null;
  return <span className="text-sm text-[var(--muted)]">
    {refs.map((ref, index) => <span key={ref.id}>{index ? ", " : ""}
      <Link className="link-quiet font-mono" href={recordHref(ref)} title={ref.label}>{ref.prefix}</Link>
    </span>)}
  </span>;
}

type Resolve = (prefixes: string[]) => RecordRef[];

function AnswerRow({ answer, resolve }: { answer: Answer; resolve: Resolve }) {
  return <li className="mt-4 border-l-2 border-[var(--line)] pl-4">
    <p>{answer.text} <Records refs={resolve(answer.records)} /></p>
    {answer.older?.length ? <p className="mt-1 text-sm text-[var(--muted)]">Older statement, the same at this filling: <Records refs={resolve(answer.older)} /></p> : null}
    <p className="mt-1 text-sm">
      <Mark value={answer.verdict} />
      {answer.decided ? <> · decided at {answer.decided}</> : null}
      {answer.verdict === "not yet compared" ? null : <> · <Level level={answer.level} /></>}
    </p>
    {answer.conditions?.length ? <p className="mt-1 text-sm"><span className="font-medium">On the condition:</span> {answer.conditions.join(" ")}</p> : null}
    {answer.price && !answer.price.startsWith("none") ? <p className="mt-1 text-sm"><span className="font-medium">Price:</span> {answer.price}</p> : null}
    {answer.checks?.length ? <ul className="mt-2 text-sm">{answer.checks.map((check) => <li className="mt-2" key={check.check}>
      <span className="font-medium">Check {check.check}{CHECK_NAMES[check.check - 1] ? `, ${CHECK_NAMES[check.check - 1].toLowerCase()}` : ""}: {check.result}{check.bridges?.length ? ", given the bridges below" : ""}.</span>{" "}
      {check.account} <Records refs={resolve(check.records ?? [])} />
      {check.theorems?.map((theorem) => <span className="font-mono text-xs text-[var(--muted)]" key={theorem}> {theorem}</span>)}
      {check.bridges?.length ? <ul className="mt-1 list-disc pl-5">{check.bridges.map((bridge) => <li key={bridge}><span className="font-medium">Bridge:</span> {bridge}</li>)}</ul> : null}
    </li>)}</ul> : null}
    {answer.note ? <p className="mt-1 text-sm text-[var(--muted)]">{answer.note}</p> : null}
  </li>;
}

/** `moved`: every answer is a statement of the floor vocabulary (`vocabularyStanding`, computed by the page). */
export function QuestionCard({ question, resolve, moved }: { question: Question; resolve: Resolve; moved?: boolean }) {
  return <section className="mt-10" id={question.id}>
    <p className="eyebrow">{question.group}</p>
    <h3 className="mt-2 font-serif text-xl">{question.question}</h3>
    <p className="mt-1 text-sm"><Mark value={question.status} />{moved ? <span className="text-[var(--muted)]"> · every answer is a statement of the floor vocabulary</span> : null}</p>
    {question.parked ? <p className="mt-3 max-w-3xl text-sm"><span className="font-medium">{question.status === "assumed" ? "Why only assumed:" : "Parked:"}</span> {question.parked}</p> : null}
    {question.answers.length
      ? <ul className="max-w-3xl">{question.answers.map((answer) => <AnswerRow answer={answer} key={answer.text} resolve={resolve} />)}</ul>
      : <p className="mt-3 text-sm text-[var(--muted)]">No answers recorded yet.</p>}
  </section>;
}
