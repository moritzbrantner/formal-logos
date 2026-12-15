import type { Metadata } from "next";

import { InvestigationNav, Mark } from "@/components/investigation";
import Link from "@/components/link";
import { Markdown } from "@/components/markdown";
import { LEVEL_NAMES, nextQuestions, tally, testsProved } from "@/lib/investigation";
import { getFacts, getInvestigation, getMethodText } from "@/lib/investigation-data";
import { parseMarkdown, sectionOf } from "@/lib/markdown";
import { sourceUrl } from "@/lib/site-state";

export const metadata: Metadata = { title: "The investigation — Formal Logos" };

const STEPS = [
  { title: "Fix the meaning", text: "Every load-bearing term gets one sense with a definition. A rival is stated in its defender's words, in the same senses.", href: "/investigation/floor", link: "Floor of meaning" },
  { title: "Record the answers", text: "A question is a proposition, its denial and any further positions. Together they must cover the question." },
  { title: "Run the checks", text: "Every answer goes through the same six checks in the same order. A failure names its mechanism and every premise it uses.", href: "/investigation/method#checks", link: "The checks" },
  { title: "Give the verdict", text: "Stop at the first check where the answers differ. The verdict lists its conditions and its price. A question that cannot be decided yet is parked, and work moves on.", href: "/investigation/method#verdict", link: "Verdicts" },
  { title: "Build on it", text: "A verdict is recorded once and used by every later question. A new verdict reopens the parked questions that were waiting for it.", href: "/investigation/board", link: "The board" },
];

function Tile({ value, label }: { value: string; label: string }) {
  return <div className="border border-[var(--line)] p-4">
    <p className="font-serif text-3xl">{value}</p>
    <p className="mt-1 text-sm text-[var(--muted)]">{label}</p>
  </div>;
}

export default function InvestigationPage() {
  const data = getInvestigation();
  const counts = tally(data, getFacts());
  const method = parseMarkdown(getMethodText());
  const checks = sectionOf(method, "checks").filter((block) => block.kind === "list" && block.ordered);
  const levels = sectionOf(method, "the-bar").filter((block) => block.kind === "table");
  const byId = new Map(data.questions.map((question) => [question.id, question]));
  const targets = data.questions.filter((question) => question.group.startsWith("target"));
  return <article className="[overflow-wrap:anywhere]">
    <h1 className="font-serif text-4xl">The investigation</h1>
    <p className="mt-4 max-w-3xl text-xl">Questions are decided one at a time by comparing their answers on a fixed list of checks. Each verdict says what it depends on, and later questions build on earlier verdicts.</p>
    <InvestigationNav current="/investigation" />

    <section className="record-section">
      <h2 className="font-serif text-2xl">Where we are</h2>
      <p className="mt-3 max-w-3xl">Edition {data.edition.number}, {data.edition.date}. The bar is level {data.edition.bar} ({LEVEL_NAMES[data.edition.bar].toLowerCase()}). {data.edition.note}</p>
      <div className="mt-5 grid max-w-4xl grid-cols-2 gap-3 sm:grid-cols-3">
        <Tile label="questions with an accepted answer" value={String(counts.accepted)} />
        <Tile label="of those, survived an independent challenge" value={String(counts.challenged)} />
        <Tile label="parked: blocked or tied" value={String(counts.blocked + counts.tied)} />
        <Tile label="held as working assumptions" value={String(counts.assumed)} />
        <Tile label="not yet started" value={String(counts.queued)} />
        <Tile label="questions whose answers are all statements of the floor vocabulary" value={`${counts.moved} of ${counts.questions}`} />
        <Tile label="basic terms fixed in Lean" value={`${counts.meaningInLean} of ${counts.meaningTotal}`} />
        <Tile label="basic terms whose statements all have a recorded restatement in the floor vocabulary (for one filling of the older statement; no verdict rests on it yet)" value={`${counts.restated} of ${counts.meaningTotal}`} />
      </div>
      <p className="mt-4 max-w-3xl text-sm text-[var(--muted)]">Nothing here is claimed to be proved true. Accepted means: preferred over every other recorded answer, at the stated level, on the stated conditions.</p>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">The next three questions</h2>
      <ol className="mt-4 max-w-3xl list-decimal pl-6">{nextQuestions(data).map((item) => <li className="mt-5" key={item.id}>
        <p className="font-serif text-xl">{byId.has(item.id) ? <Link className="link-quiet" href={`/investigation/board#${item.id}`}>{item.question}</Link> : item.question}</p>
        <p className="mt-1">{item.why}</p>
        {item.tests?.length ? <p className="mt-1 text-sm">{testsProved(item)} of {item.tests.length} named tests are written as Lean theorems.</p> : null}
        {item.unblocks.length ? <p className="mt-1 text-sm text-[var(--muted)]">A verdict here reopens: {item.unblocks.map((id) => byId.get(id)?.question).join("; ")}</p> : null}
      </li>)}</ol>
      <p className="mt-5 text-sm"><Link className="link-quiet" href="/investigation/board">The whole queue, {data.queue.length} questions</Link></p>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">How it fits together</h2>
      <ol className="mt-4 grid max-w-5xl gap-3 sm:grid-cols-2 lg:grid-cols-5">{STEPS.map((step, index) => <li className="border border-[var(--line)] p-4" key={step.title}>
        <p className="eyebrow">Step {index + 1}</p>
        <p className="mt-2 font-medium">{step.title}</p>
        <p className="mt-2 text-sm">{step.text}</p>
        {step.href ? <p className="mt-2 text-sm"><Link className="link-quiet" href={step.href}>{step.link}</Link></p> : null}
      </li>)}</ol>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">The targets</h2>
      <p className="mt-3 max-w-3xl">The queue is currently aimed at four questions about the foundation of what exists.</p>
      <ul className="mt-4 max-w-3xl">{targets.map((question) => <li className="mt-4 border-l-2 border-[var(--line)] pl-4" key={question.id}>
        <p><Link className="link-quiet" href={`/investigation/board#${question.id}`}>{question.question}</Link></p>
        <p className="mt-1 text-sm"><Mark value={question.status} />{question.parked ? <span className="text-[var(--muted)]"> · {question.parked}</span> : null}</p>
      </li>)}</ul>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">The standards</h2>
      <p className="mt-3 max-w-3xl">Every answer to a question goes through these checks, in this order. They are quoted from the <Link className="link-quiet" href="/investigation/method">binding method</Link>.</p>
      <Markdown blocks={checks} resolve={(href) => href} />
      <p className="mt-6 max-w-3xl">Every verdict also carries a level, which says how hard it has been tested.</p>
      <Markdown blocks={levels} resolve={(href) => href} />
      <p className="mt-4 max-w-3xl text-sm text-[var(--muted)]">The bar starts low so that work can start, and is raised in later editions. Raising it makes weaker rows provisional; it reverses none.</p>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">What earlier work changed</h2>
      <ol className="mt-4 max-w-3xl">{data.landscape.map((entry) => <li className="mt-5 border-l-2 border-[var(--line)] pl-4" key={entry.title}>
        <p className="eyebrow">{entry.date}</p>
        <p className="mt-1 font-medium">{entry.title}</p>
        <p className="mt-1">{entry.change}</p>
        <p className="mt-1 text-sm"><a className="link-quiet" href={sourceUrl(entry.source)}>Source</a></p>
      </li>)}</ol>
    </section>
  </article>;
}
