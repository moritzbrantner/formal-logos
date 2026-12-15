import type { Metadata } from "next";

import { InvestigationNav, Mark, QuestionCard, Records } from "@/components/investigation";
import Link from "@/components/link";
import { testsProved, vocabularyStanding } from "@/lib/investigation";
import { getFacts, getInvestigation, getRecordIndex, resolveAll } from "@/lib/investigation-data";

export const metadata: Metadata = { title: "The board — Formal Logos" };

export default function BoardPage() {
  const data = getInvestigation();
  const index = getRecordIndex();
  const facts = getFacts();
  const resolve = (prefixes: string[]) => resolveAll(index, prefixes);
  const byId = new Map(data.questions.map((question) => [question.id, question]));
  const targets = data.questions.filter((question) => question.group.startsWith("target"));
  const floor = data.questions.filter((question) => !question.group.startsWith("target"));
  return <article className="[overflow-wrap:anywhere]">
    <h1 className="font-serif text-4xl">The board</h1>
    <p className="mt-4 max-w-3xl text-xl">Every question under investigation, in the order it will be worked on, with each answer and its verdict.</p>
    <InvestigationNav current="/investigation/board" />

    <section className="record-section">
      <h2 className="font-serif text-2xl">The queue</h2>
      <p className="mt-3 max-w-3xl">One ordered list. A question leaves it only with a verdict, and comes back only for a stated reason.</p>
      <ol className="mt-4 max-w-3xl list-decimal pl-6">{data.queue.map((item) => <li className="mt-4" key={item.id}>
        <p className="font-medium">{byId.has(item.id) ? <a className="link-quiet" href={`#${item.id}`}>{item.question}</a> : item.question}</p>
        <p className="mt-1 text-sm">{item.why}</p>
        {item.tests?.length ? <>
          <p className="mt-2 text-sm font-medium">{testsProved(item)} of {item.tests.length} tests written as Lean theorems</p>
          <ul className="mt-1 list-disc pl-5 text-sm">{item.tests.map((test) => <li className="mt-1" key={test.name}>
            <span className="font-medium">{test.name}.</span> {test.claim} {test.theorem ? <span className="font-mono text-xs">{test.theorem}</span> : <span className="text-[var(--muted)]">Not yet in Lean.</span>}
          </li>)}</ul>
        </> : null}
        {item.unblocks.length ? <p className="mt-1 text-sm text-[var(--muted)]">A verdict here reopens: {item.unblocks.map((id, at) => <span key={id}>{at ? "; " : ""}<a className="link-quiet" href={`#${id}`}>{byId.get(id)?.question}</a></span>)}</p> : null}
      </li>)}</ol>
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">The targets</h2>
      <p className="mt-3 max-w-3xl">The questions the queue is currently aimed at. <Mark value="blocked" /> and <Mark value="tied" /> questions are parked with a note on what would reopen them; work continues elsewhere.</p>
      {targets.map((question) => <QuestionCard key={question.id} moved={vocabularyStanding(question, facts).moved} question={question} resolve={resolve} />)}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Floor and assumptions</h2>
      <p className="mt-3 max-w-3xl">Explained on the <Link className="link-quiet" href="/investigation/floor">floor page</Link>; listed here so the board is complete.</p>
      {floor.map((question) => <QuestionCard key={question.id} moved={vocabularyStanding(question, facts).moved} question={question} resolve={resolve} />)}
    </section>

    <section className="record-section">
      <h2 className="font-serif text-2xl">Proved in Lean</h2>
      <p className="mt-3 max-w-3xl">A proof shows that a conclusion follows from its premises. It does not show that the premises hold; that is what the verdicts are for. These are the proofs the verdicts above rely on. All verified results are under <Link className="link-quiet" href="/results">Results</Link>.</p>
      <ul className="mt-4 max-w-3xl">{data.proved.map((row) => <li className="mt-4 border-l-2 border-[var(--line)] pl-4" key={row.text}>
        <p>{row.text} <Records refs={resolve(row.records)} /></p>
        <p className="mt-1 text-sm text-[var(--muted)]">
          Used by: {byId.has(row.used_by) ? <a className="link-quiet" href={`#${row.used_by}`}>{byId.get(row.used_by)?.question}</a> : row.used_by}
          {row.theorems?.map((theorem) => <span key={theorem}> · <span className="font-mono">{theorem}</span></span>)}
        </p>
      </li>)}</ul>
    </section>
  </article>;
}
